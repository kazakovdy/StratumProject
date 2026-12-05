// stratum.fsx — read, dump and generate Stratum 2000 (v3.x) projects without the UI.
//
//   dotnet fsi stratum.fsx dump    <file.cls | file.spj | project-folder>
//   dotnet fsi stratum.fsx gen     <spec.json> <out-folder> [--stratum <path to stratum CLI>] [--no-compile]
//   dotnet fsi stratum.fsx check   <project-folder>     (re-parse and re-serialise every .cls)
//   dotnet fsi stratum.fsx extract <project-folder> <spec.json>   (existing project → spec, lossy)
//
// Byte layouts are reverse-engineered from real projects (see FORMAT.md next to this script).
// Bytecode (section 0x0d) is produced by the open-source Stratum Modern compiler
// (github.com/Lunch418/stratum, `stratum convert ... --to stratum2000`); everything else
// (section layout, CRLF text, variable flags, scheme graphics, .spj) is written here.

open System
open System.IO
open System.Text
open System.Text.Json
open System.Text.Json.Nodes

Encoding.RegisterProvider CodePagesEncodingProvider.Instance
let cp1251 = Encoding.GetEncoding 1251
Console.OutputEncoding <- Encoding.UTF8

// ───────────────────────────── binary helpers ─────────────────────────────

type Rd(data: byte[], start: int) =
    let mutable pos = start
    member _.Pos with get () = pos and set v = pos <- v
    member _.Data = data
    member _.Eof = pos >= data.Length
    member _.U8() = let v = data.[pos] in pos <- pos + 1; v
    member _.U16() = let v = BitConverter.ToUInt16(data, pos) in pos <- pos + 2; v
    member _.I16() = let v = BitConverter.ToInt16(data, pos) in pos <- pos + 2; v
    member _.U32() = let v = BitConverter.ToUInt32(data, pos) in pos <- pos + 4; v
    member _.F64() = let v = BitConverter.ToDouble(data, pos) in pos <- pos + 8; v
    member _.Bytes n = let v = data.[pos .. pos + n - 1] in pos <- pos + n; v
    member r.Str() = let n = int (r.U16()) in cp1251.GetString(r.Bytes n)

type Wr() =
    let ms = new MemoryStream()
    member _.Pos = int ms.Position
    member _.U8(v: byte) = ms.WriteByte v
    member _.U16(v: int) = ms.Write(BitConverter.GetBytes(uint16 v), 0, 2)
    member _.U32(v: uint32) = ms.Write(BitConverter.GetBytes v, 0, 4)
    member _.F64(v: float) = ms.Write(BitConverter.GetBytes v, 0, 8)
    member _.Bytes(b: byte[]) = ms.Write(b, 0, b.Length)
    member w.Str(s: string) = let b = cp1251.GetBytes s in w.U16 b.Length; w.Bytes b
    member _.ToArray() = ms.ToArray()

// ───────────────────────────── .cls model ─────────────────────────────

module Sec =
    let FLAGS, LINKS, ICON, SCHEMEGFX, TEXT, X0B, PICTURE, CODE, DESCR, VARS, CHILDREN =
        0x04, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x11
    let ICONIDX, STAMP, ICONFILE, EQUATIONS = 0x14, 0x15, 0x16, 0x1e
    /// Sections the environment reads lazily; they get an entry in the trailing index.
    let indexed = set [ TEXT; ICON; SCHEMEGFX; PICTURE; DESCR ]
    let name id =
        match id with
        | 0x04 -> "flags" | 0x07 -> "links" | 0x08 -> "icon" | 0x09 -> "scheme-graphics" | 0x0a -> "text"
        | 0x0b -> "x0b" | 0x0c -> "image-graphics" | 0x0d -> "bytecode" | 0x0e -> "description"
        | 0x0f -> "vars" | 0x11 -> "children" | 0x14 -> "icon-index" | 0x15 -> "timestamp"
        | 0x16 -> "icon-file" | 0x1e -> "equations" | _ -> sprintf "?%02x" id

type Var = { Name: string; Descr: string; Default: string; Type: string; Flags: uint32 }
type Child = { Class: string; Handle: int; Inst: string; X: float; Y: float; CFlags: byte }
type Link = { Src: int; Dst: int; Own: int; LFlags: uint32; Reserved: int; Pairs: (string * string) list }

/// A class file is kept as an ordered list of raw sections, so unknown data round-trips.
type Cls = { Version: uint32; Name: string; Sections: (int * byte[]) list; Index: (uint32 * int) list }

/// Length of a section body that starts at r.Pos (needed to split the stream).
let bodyLen (id: int) (d: byte[]) (p: int) (version: uint32) =
    let u16 o = int (BitConverter.ToUInt16(d, o))
    let u32 o = int (BitConverter.ToUInt32(d, o))
    let rec strs o n = if n = 0 then o else strs (o + 2 + u16 o) (n - 1)
    match id with
    | 0x04 | 0x15 -> 4
    | 0x0b | 0x14 -> 2
    | 0x0a | 0x0e | 0x16 -> 2 + u16 p
    | 0x08 | 0x09 | 0x0c -> u32 p
    | 0x0d -> 4 + 2 * u32 p
    | 0x0f ->
        let n = u16 p
        let mutable o = p + 2
        for _ in 1 .. n do o <- strs o 4 + 4
        o - p
    | 0x11 ->
        let n = u16 p
        let mutable o = p + 2
        for _ in 1 .. n do
            o <- strs o 1 + 2
            o <- strs o 1
            o <- o + (if version >= 0x3002u then 16 else 4) + 1
        o - p
    | 0x07 ->
        let n = u16 p
        let mutable o = p + 2
        for _ in 1 .. n do
            let pairs = u16 (o + 10)
            o <- strs (o + 14) (2 * pairs)
        o - p
    | _ -> failwithf "unknown section 0x%02x at %d" id p

let parseCls (d: byte[]) =
    if d.Length < 16 || d.[0] <> byte 'S' || d.[1] <> byte 'B' then failwith "not a .cls (no SB signature)"
    let r = Rd(d, 2)
    let version = r.U32()
    let bodyEnd = int (r.U32())
    let indexSize = int (r.U32())
    let name = r.Str()
    let secs = ResizeArray()
    let mutable fin = false
    while not fin && r.Pos + 2 <= d.Length do
        let id = int (r.U16())
        if id = 0 then fin <- true
        elif id = Sec.EQUATIONS then
            // opaque until the timestamp / end marker that bodyEnd points at
            let stop = if bodyEnd > r.Pos then bodyEnd - 2 else d.Length
            secs.Add(id, r.Bytes(stop - r.Pos))
        else
            let n = bodyLen id d r.Pos version
            secs.Add(id, r.Bytes n)
            if id = Sec.STAMP && r.Pos = bodyEnd + 4 then ()
    let index =
        let ir = Rd(d, d.Length - indexSize)
        [ for _ in 1 .. indexSize / 6 -> let off = ir.U32() in off, int (ir.U16()) ]
    { Version = version; Name = name; Sections = List.ofSeq secs; Index = index }

let section id (c: Cls) = c.Sections |> List.tryFind (fst >> (=) id) |> Option.map snd

let readVars (b: byte[]) =
    let r = Rd(b, 0)
    [ for _ in 1 .. int (r.U16()) ->
        let n = r.Str() in let ds = r.Str() in let df = r.Str() in let t = r.Str()
        { Name = n; Descr = ds; Default = df; Type = t; Flags = r.U32() } ]

let readChildren version (b: byte[]) =
    let r = Rd(b, 0)
    [ for _ in 1 .. int (r.U16()) ->
        let cl = r.Str() in let h = int (r.U16()) in let inst = r.Str()
        let x, y = if version >= 0x3002u then r.F64(), r.F64() else float (r.I16()), float (r.I16())
        { Class = cl; Handle = h; Inst = inst; X = x; Y = y; CFlags = r.U8() } ]

let readLinks (b: byte[]) =
    let r = Rd(b, 0)
    [ for _ in 1 .. int (r.U16()) ->
        let s = int (r.U16()) in let t = int (r.U16()) in let own = int (r.U16())
        let fl = r.U32() in let n = int (r.U16()) in let res = int (r.U16())
        { Src = s; Dst = t; Own = own; LFlags = fl; Reserved = res
          Pairs = [ for _ in 1 .. n -> let a = r.Str() in a, r.Str() ] } ]

let strBody (b: byte[]) = Rd(b, 0).Str()

// ── writing ──

let writeVars (vs: Var list) =
    let w = Wr()
    w.U16 vs.Length
    for v in vs do w.Str v.Name; w.Str v.Descr; w.Str v.Default; w.Str v.Type; w.U32 v.Flags
    w.ToArray()

let writeChildren (cs: Child list) =
    let w = Wr()
    w.U16 cs.Length
    for c in cs do w.Str c.Class; w.U16 c.Handle; w.Str c.Inst; w.F64 c.X; w.F64 c.Y; w.U8 c.CFlags
    w.ToArray()

let writeLinks (ls: Link list) =
    let w = Wr()
    w.U16 ls.Length
    for l in ls do
        w.U16 l.Src; w.U16 l.Dst; w.U16 l.Own; w.U32 l.LFlags; w.U16 l.Pairs.Length; w.U16 l.Reserved
        for a, b in l.Pairs do w.Str a; w.Str b
    w.ToArray()

let strSec (s: string) = let w = Wr() in w.Str s; w.ToArray()
let u16Sec (v: int) = BitConverter.GetBytes(uint16 v)
let u32Sec (v: uint32) = BitConverter.GetBytes v
/// Graphics sections (0x08/0x09/0x0c): u32 total (incl. itself) · u32 0 · u32 vdrLen · vdr
let graphicsSec (vdr: byte[]) =
    let w = Wr()
    w.U32(uint32 (12 + vdr.Length)); w.U32 0u; w.U32(uint32 vdr.Length); w.Bytes vdr
    w.ToArray()
let graphicsPayload (b: byte[]) = if b.Length >= 12 then b.[12..] else [||]

/// Serialise: header, sections in the given order, 00 00 end marker, index.
/// The timestamp section (0x15) is forced to be last; bodyEnd points at its u32.
let writeCls (c: Cls) =
    let secs =
        let others = c.Sections |> List.filter (fst >> (<>) Sec.STAMP)
        let stamp = c.Sections |> List.tryFind (fst >> (=) Sec.STAMP)
                    |> Option.defaultValue (Sec.STAMP, u32Sec (uint32 (DateTimeOffset.UtcNow.ToUnixTimeSeconds())))
        others @ [ stamp ]
    let w = Wr()
    w.Bytes "SB"B
    w.U32 c.Version
    w.U32 0u; w.U32 0u // patched below
    w.Str c.Name
    let index = ResizeArray()
    let mutable bodyEnd = 0
    for id, body in secs do
        if Sec.indexed.Contains id then index.Add(uint32 (w.Pos - 6), id)
        w.U16 id
        if id = Sec.STAMP then bodyEnd <- w.Pos
        w.Bytes body
    w.U16 0
    for off, id in index do w.U32 off; w.U16 id
    let a = w.ToArray()
    BitConverter.GetBytes(uint32 bodyEnd).CopyTo(a, 6)
    BitConverter.GetBytes(uint32 (index.Count * 6)).CopyTo(a, 10)
    a

// ───────────────────────────── VDR (2D graphics space) ─────────────────────────────

type VObj = { VType: int; VHandle: int; VFlags: int; Info: string }

/// Light-weight VDR v3 summary reader (objects + tool files), used by `dump`.
let summariseVdr (v: byte[]) =
    try
        if v.Length < 8 || v.[0] <> byte '2' || v.[1] <> byte 'D' then sprintf "  (graphics %d bytes, not 2D)" v.Length
        else
            let r = Rd(v, 2)
            let ver = r.U16()
            if ver < 0x0300us then sprintf "  (2D v%x graphics, %d bytes — pre-3.0 layout, not summarised)" ver v.Length
            else
                r.Pos <- 6
                let _hid = r.U16() in let _hsz = r.U32()
                let ox, oy, sx, sy, ww, wh = r.F64(), r.F64(), r.F64(), r.F64(), r.F64(), r.F64()
                r.Pos <- r.Pos + 10
                let sb = StringBuilder()
                sb.AppendFormat("  2D v{0:x} org=({1},{2}) scale=({3},{4}) win=({5},{6})\n", ver, ox, oy, sx, sy, ww, wh) |> ignore
                while r.Pos + 6 <= v.Length do
                    let start = r.Pos
                    let id = int (r.U16()) in let size = int (r.U32())
                    let count = int (r.U16())
                    r.Pos <- r.Pos + 4
                    match id with
                    | 1021 ->
                        let hs = [ for _ in 1 .. count -> int (r.U16()) ]
                        sb.AppendFormat("  [1021 z-order] {0}\n", String.Join(",", hs)) |> ignore
                    | 1020 ->
                        let _lead = r.U8() in let root = r.U16()
                        sb.AppendFormat("  [1020 objects] count={0} root={1}\n", count, root) |> ignore
                        for _ in 1 .. count do
                            let os = r.Pos
                            let t = int (r.U16()) in let sz = int (r.U32()) in let h = int (r.U16()) in let fl = int (r.U16())
                            let info =
                                match t with
                                | 20 ->
                                    r.Pos <- r.Pos + 32
                                    let pen = r.U16() in let br = r.U16() in let n = int (r.U16())
                                    let pts = [ for _ in 1 .. n -> let x = r.F64() in sprintf "(%g,%g)" x (r.F64()) ]
                                    sprintf "polyline pen=%d brush=%d %s" pen br (String.Join(" ", pts))
                                | 21 | 22 ->
                                    let x, y, w, h = r.F64(), r.F64(), r.F64(), r.F64()
                                    let a, b, c, d = r.F64(), r.F64(), r.F64(), r.F64()
                                    let _u = r.U16() in let dib = r.U16()
                                    sprintf "%s at (%g,%g) %gx%g src=(%g,%g,%g,%g) dib=%d" (if t = 22 then "double-bitmap" else "bitmap") x y w h a b c d dib
                                | 3 | 4 | 5 ->
                                    r.Pos <- r.Pos + 6
                                    let n = int (r.U16())
                                    r.Pos <- r.Pos + 4
                                    sprintf "group [%s]" (String.Join(",", [ for _ in 1 .. n -> int (r.U16()) ]))
                                | 23 -> let x, y = r.F64(), r.F64() in sprintf "text at (%g,%g)" x y
                                | 26 -> let x, y = r.F64(), r.F64() in r.Pos <- r.Pos + 16; sprintf "control at (%g,%g) %s" x y (r.Str())
                                | _ -> sprintf "type %d" t
                            sb.AppendFormat("    #{0,-4} flags=0x{1:x4} {2}\n", h, fl, info) |> ignore
                            r.Pos <- os + sz
                    | 1006 | 1007 ->
                        let _lead = r.U8() in let _root = r.U16()
                        for _ in 1 .. count do
                            let os = r.Pos
                            let t = int (r.U16()) in let sz = int (r.U16())
                            if t = 110 || t = 111 then
                                r.Pos <- r.Pos + 2
                                let refs = r.U16() in let h = r.U16()
                                sb.AppendFormat("  [dib #{0}] file {1} (refs {2})\n", h, r.Str(), refs) |> ignore
                            else sb.AppendFormat("  [dib] embedded bitmap type {0}, {1} bytes\n", t, sz) |> ignore
                            r.Pos <- os + sz
                    | _ -> sb.AppendFormat("  [{0}] {1} items, {2} bytes\n", id, count, size) |> ignore
                    r.Pos <- start + size
                sb.ToString().TrimEnd()
    with e -> sprintf "  (graphics: %s)" e.Message

// ── VDR writer for scheme sheets ──

/// Column count of the standard icon sheets (.dbm): icon N sits at
/// ((N % cols)·32, (N / cols)·32). Derived from real schemes; unknown sheets → 1 column.
let dbmColumns (file: string) =
    match file.ToUpperInvariant() with
    | "SYSTEM.DBM" -> 2 | "SIGNS.DBM" -> 3 | "SCIENCE.DBM" -> 4 | "WINDOWS.DBM" -> 16 | _ -> 1

type SchemeIcon = { Handle: int; X: float; Y: float; Dbm: string; IconIndex: int }  // Handle = child handle (the group)
type SchemePad = { PHandle: int; PX: float; PY: float }
type SchemeLine = { LHandle: int; Points: (float * float) list; Wire: bool }
/// Text label on the sheet. `Name` makes it findable with GetObject2dByName (e.g. "txt12").
/// Text may contain line breaks (stored as CRLF). Color is a COLORREF (0x00BBGGRR).
type SchemeLabel = { Text: string; LX: float; LY: float; Name: string; Size: int; Bold: bool; Color: uint32 }

/// Static polygon/polyline drawn on the sheet (visible in the editor and in model windows).
/// Fill < 0 = no fill; Line/Fill are COLORREF (0x00BBGGRR). Name makes it findable with GetObject2dByName.
type SchemeShape = { SName: string; Pts: (float * float) list; Fill: int64; Line: uint32; Width: int }

/// LOGFONT-style font record (type 105, 68 bytes) as the editor writes it: header, 5×i16
/// (height, width, escapement, orientation, weight), 8 attribute bytes (italic … pitch),
/// 32-byte face name, 8 trailing bytes (first = point size ≈ |height|·1.5).
let private fontRecord (handle: int) (refs: int) (size: int) (bold: bool) =
    let w = Wr()
    w.U16 105; w.U16 68; w.U16 0; w.U16 refs; w.U16 handle
    w.U16(-size &&& 0xffff); w.U16 0; w.U16 0; w.U16 0; w.U16(if bold then 700 else 400)
    w.Bytes [| 0uy; 0uy; 0uy; 204uy; 0uy; 0uy; 0uy; 0uy |]          // charset 204 = RUSSIAN_CHARSET
    let face = Array.zeroCreate<byte> 32
    let f = cp1251.GetBytes "Arial CYR" in f.CopyTo(face, 0)
    w.Bytes face
    w.U32(uint32 (int (Math.Round(float size * 1.5)))); w.U32 1u
    w.ToArray()

/// Name block appended to an object record (v3): u16 0xCD, u32 len (incl. these 6 bytes), bytes.
let private nameBlock (name: string) =
    if name = "" then [||]
    else
        let b = cp1251.GetBytes name
        let w = Wr() in w.U16 0xcd; w.U32(uint32 (6 + b.Length)); w.Bytes b; w.ToArray()

/// Rough text extent for Arial at `size` px (the environment recomputes it on display).
let textExtent (text: string) (size: int) =
    let lines = text.Replace("\r\n", "\n").Split('\n')
    let longest = lines |> Array.map (fun l -> l.Length) |> Array.max
    float longest * float size * 0.66 + 8.0, float lines.Length * float size * 1.25

let private chunkHeader (w: Wr) id (body: byte[]) =
    w.U16 id; w.U32(uint32 (6 + body.Length)); w.Bytes body

let private listChunk id (count: int) (delta: int) (lead: (int option)) (items: byte[]) =
    let b = Wr()
    let cap = max delta (((count + delta - 1) / delta) * delta)
    b.U16 count; b.U16 cap; b.U16 delta
    match lead with Some root -> b.U8 1uy; b.U16 root | None -> ()
    b.Bytes items
    let w = Wr()
    chunkHeader w id (b.ToArray())
    w.ToArray()

/// Build a v3.0 2D space holding: one group+double-bitmap per child icon, a VARPOINT pad per
/// parent-side link end, a polyline per link (the objects the editor creates) and text labels.
let buildSchemeVdrEx (icons: SchemeIcon list) (pads: SchemePad list) (lines: SchemeLine list) (labels: SchemeLabel list) (shapes: SchemeShape list) (linkColor: uint32) (drawWires: bool) =
    // tool tables: one pen (links), one double-dib reference per icon file, fonts/strings/texts per label
    let files = (if pads.IsEmpty then [] else [ "VARPOINT.DBM" ]) @ (icons |> List.map (fun i -> i.Dbm) |> List.distinct)
    let dibOf f = 1 + List.findIndex ((=) f) files
    // object records are collected per handle and written in ascending handle order:
    // Stratum 2000 hangs/crashes while loading a sheet whose object list is not sorted
    let records = ResizeArray<int * byte[]>()
    let mutable objs = Wr()
    let mutable nobj = 0
    let mutable curH = 0
    let startRec (h: int) = objs <- Wr(); curH <- h
    let finish () = records.Add(curH, objs.ToArray())
    let doubleBitmap h flags x y (srcX: float) (srcY: float) dib =
        startRec h
        objs.U16 22; objs.U32 78u; objs.U16 h; objs.U16 flags
        objs.F64 x; objs.F64 y; objs.F64 32.0; objs.F64 32.0
        objs.F64 srcX; objs.F64 srcY; objs.F64 32.0; objs.F64 32.0
        objs.U16 0; objs.U16 dib
        finish ()
        nobj <- nobj + 1
    for p in pads do doubleBitmap p.PHandle 0 p.PX p.PY 0.0 0.0 (dibOf "VARPOINT.DBM")
    for i in icons do
        let cols = dbmColumns i.Dbm
        doubleBitmap (i.Handle - 1) 0x1000 i.X i.Y (float (i.IconIndex % cols) * 32.0) (float (i.IconIndex / cols) * 32.0) (dibOf i.Dbm)
        // group: nested z-order chunk with the bitmap handle
        startRec i.Handle
        objs.U16 3; objs.U32 24u; objs.U16 i.Handle; objs.U16 0x1000
        objs.U16 1021; objs.U32 14u; objs.U16 1; objs.U16 4; objs.U16 4; objs.U16(i.Handle - 1)
        finish ()
        nobj <- nobj + 1
    let polylineEx (h: int) (flags: int) (pen: int) (brush: int) (name: string) (pts: (float * float) list) =
        let xs = pts |> List.map fst in let ys = pts |> List.map snd
        let x0, y0 = List.min xs, List.min ys
        let nb = nameBlock name
        startRec h
        objs.U16 20; objs.U32(uint32 (2 + 4 + 2 + 2 + 32 + 6 + 16 * pts.Length + 1 + nb.Length)); objs.U16 h; objs.U16 flags
        objs.F64 x0; objs.F64 y0; objs.F64(List.max xs - x0); objs.F64(List.max ys - y0)
        objs.U16 pen; objs.U16 brush; objs.U16 pts.Length
        for x, y in pts do objs.F64 x; objs.F64 y
        objs.U8 0uy
        objs.Bytes nb
        finish ()
        nobj <- nobj + 1
    let polyline (h: int) (flags: int) (pts: (float * float) list) = polylineEx h flags 1 0 "" pts
    // 0x1800: link line, a scheme element — shown in the editor, hidden in model windows
    for l in lines do polyline l.LHandle 0x1800 l.Points
    // labels: object handles continue after everything else on the sheet
    let firstLabel =
        1 + List.max (0 :: [ for i in icons -> i.Handle ] @ [ for p in pads -> p.PHandle ] @ [ for l in lines -> l.LHandle ])
    let fontKeys = labels |> List.map (fun l -> l.Size, l.Bold) |> List.distinct
    let fontOf (l: SchemeLabel) = 1 + List.findIndex ((=) (l.Size, l.Bold)) fontKeys
    // visible copies of the link lines for model windows
    let firstWire = firstLabel + labels.Length
    let wires = if drawWires then lines |> List.filter (fun l -> l.Wire) else []
    wires |> List.iteri (fun k l -> polyline (firstWire + k) 0 l.Points)
    let firstShape = firstWire + wires.Length
    // pens: index 1 = link pen (when there are links), then one per distinct (color,width) of the shapes
    let basePen = if lines.IsEmpty then 0 else 1
    let penKeys = shapes |> List.map (fun s -> s.Line, s.Width) |> List.distinct
    let brushKeys = shapes |> List.choose (fun s -> if s.Fill >= 0L then Some s.Fill else None) |> List.distinct
    shapes |> List.iteri (fun k s ->
        let pen = basePen + 1 + List.findIndex ((=) (s.Line, s.Width)) penKeys
        let br = if s.Fill >= 0L then 1 + List.findIndex ((=) s.Fill) brushKeys else 0
        polylineEx (firstShape + k) 0 pen br s.SName s.Pts)
    labels |> List.iteri (fun k l ->
        let w, h = textExtent l.Text l.Size
        let name = nameBlock l.Name
        startRec (firstLabel + k)
        objs.U16 23; objs.U32(uint32 (62 + name.Length)); objs.U16(firstLabel + k); objs.U16 0
        objs.F64 l.LX; objs.F64 l.LY; objs.F64 w; objs.F64 h
        objs.U16(k + 1); objs.Bytes(Array.zeroCreate 18)
        objs.Bytes name
        finish ()
        nobj <- nobj + 1)
    let zorder =
        [ for k in 0 .. shapes.Length - 1 -> firstShape + k ]
        @ [ for l in lines -> l.LHandle ] @ [ for k in 0 .. wires.Length - 1 -> firstWire + k ]
        @ [ for p in pads -> p.PHandle ] @ [ for i in icons -> i.Handle - 1 ]
        @ [ for k in 0 .. labels.Length - 1 -> firstLabel + k ]
    let z = Wr() in (for h in zorder do z.U16 h)
    let pens = Wr()
    pens.U16 101; pens.U16 20; pens.U16 0; pens.U16(lines.Length + wires.Length); pens.U16 1
    pens.U32 linkColor; pens.U16 0; pens.U16 0; pens.U16 13
    penKeys |> List.iteri (fun k (color, width) ->
        let refs = shapes |> List.filter (fun s -> (s.Line, s.Width) = (color, width)) |> List.length
        pens.U16 101; pens.U16 20; pens.U16 0; pens.U16 refs; pens.U16(basePen + 1 + k)
        pens.U32 color; pens.U16 0; pens.U16 width; pens.U16 13)
    let brushes = Wr()
    brushKeys |> List.iteri (fun k color ->
        let refs = shapes |> List.filter (fun s -> s.Fill = color) |> List.length
        brushes.U16 102; brushes.U16 22; brushes.U16 0; brushes.U16 refs; brushes.U16(k + 1)
        brushes.U32(uint32 color); brushes.U16 0; brushes.U16 0; brushes.U16 13; brushes.U16 0)
    let dibs = Wr()
    files |> List.iteri (fun k f ->
        let refs = if f = "VARPOINT.DBM" then pads.Length else icons |> List.filter (fun i -> i.Dbm = f) |> List.length
        dibs.U16 111; dibs.U16(10 + 2 + cp1251.GetByteCount f); dibs.U16 0; dibs.U16 refs; dibs.U16(k + 1); dibs.Str f)
    let fonts = Wr()
    fontKeys |> List.iteri (fun k (size, bold) ->
        fonts.Bytes(fontRecord (k + 1) (labels |> List.filter (fun l -> (l.Size, l.Bold) = (size, bold)) |> List.length) size bold))
    let strings = Wr()
    labels |> List.iteri (fun k l ->
        let b = cp1251.GetBytes(l.Text.Replace("\r\n", "\n").Replace("\n", "\r\n"))
        strings.U16 106; strings.U16(12 + b.Length); strings.U16 0; strings.U16 1; strings.U16(k + 1); strings.U16 b.Length; strings.Bytes b)
    let texts = Wr()
    labels |> List.iteri (fun k l ->
        // text tool: nested chunk 1011 with one fragment (fg, bg = transparent, font, string)
        texts.U16 107; texts.U16 34; texts.U16 0; texts.U16 1; texts.U16(k + 1)
        texts.U16 1011; texts.U32 24u; texts.U16 1; texts.U16 5; texts.U16 5
        texts.U32 l.Color; texts.U32 0x01000000u; texts.U16(fontOf l); texts.U16(k + 1))
    let chunks =
        [ listChunk 1021 zorder.Length 10 None (z.ToArray())
          listChunk 1020 nobj 10 (Some 0xffff) (records |> Seq.sortBy fst |> Seq.map snd |> Array.concat)
          if not lines.IsEmpty || not shapes.IsEmpty then listChunk 1004 (basePen + penKeys.Length) 10 (Some 0xffff) (pens.ToArray())
          if not brushKeys.IsEmpty then listChunk 1005 brushKeys.Length 10 (Some 0xffff) (brushes.ToArray())
          if not files.IsEmpty then listChunk 1007 files.Length 10 (Some 0xffff) (dibs.ToArray())
          if not labels.IsEmpty then
              listChunk 1008 fontKeys.Length 10 (Some 0xffff) (fonts.ToArray())
              listChunk 1009 labels.Length 10 (Some 0xffff) (strings.ToArray())
              listChunk 1010 labels.Length 10 (Some 0xffff) (texts.ToArray()) ]
        |> Array.concat
    let w = Wr()
    w.Bytes "2D"B; w.U16 0x0300; w.U16 0x0300
    w.U16 0xcc; w.U32(uint32 (6 + 48 + 2 + 8 + chunks.Length))
    for v in [ 0.0; 0.0; 100.0; 100.0; 100.0; 100.0 ] do w.F64 v
    w.U16 0; w.Bytes(Array.zeroCreate 8)
    w.Bytes chunks
    w.ToArray()

let buildSchemeVdr icons pads lines = buildSchemeVdrEx icons pads lines [] [] 0x0000FFu false

/// Split a v3 VDR into its 70-byte header and (id, whole chunk bytes) list.
let vdrChunks (v: byte[]) =
    let mutable o = 70
    let chunks = ResizeArray()
    while o + 6 <= v.Length do
        let id = int (BitConverter.ToUInt16(v, o)) in let sz = int (BitConverter.ToUInt32(v, o + 2))
        if sz < 6 then o <- v.Length
        else chunks.Add(id, v.[o .. o + sz - 1]); o <- o + sz
    v.[0..69], List.ofSeq chunks

let vdrAssemble (header: byte[]) (chunks: (int * byte[]) list) =
    let body = chunks |> List.map snd |> Array.concat
    let h = Array.copy header
    BitConverter.GetBytes(uint32 (64 + body.Length)).CopyTo(h, 8)
    Array.append h body

/// Replace the text of every string tool (chunk 1009) in a picture and re-centre single-line
/// text objects horizontally inside the picture's first polyline (used for VAR squares: "A" → "Q1").
let relabelPicture (v: byte[]) (text: string) (charWidth: float) =
    let header, chunks = vdrChunks v
    let b = cp1251.GetBytes text
    let frame =
        // bbox of the first polyline: x, w
        chunks |> List.tryPick (fun (id, c) ->
            if id <> 1020 then None
            else
                let mutable o = 6 + 6 + 3
                let mutable found = None
                while found.IsNone && o + 10 < c.Length do
                    let t = int (BitConverter.ToUInt16(c, o)) in let sz = int (BitConverter.ToUInt32(c, o + 2))
                    if t = 20 then found <- Some(BitConverter.ToDouble(c, o + 10), BitConverter.ToDouble(c, o + 26))
                    o <- o + sz
                found)
    let chunks =
        chunks |> List.map (fun (id, c) ->
            match id with
            | 1009 ->
                // records: u16 106, u16 size, u16 0, u16 refs, u16 handle, str
                let w = Wr()
                let count = int (BitConverter.ToUInt16(c, 6))
                w.Bytes c.[6 .. 6 + 8]          // count, cap, delta, lead, root
                let mutable o = 15
                for _ in 1 .. count do
                    let sz = int (BitConverter.ToUInt16(c, o + 2))
                    w.U16 106; w.U16(12 + b.Length); w.Bytes c.[o + 4 .. o + 9]; w.U16 b.Length; w.Bytes b
                    o <- o + sz
                let body = w.ToArray()
                let ww = Wr() in ww.U16 1009; ww.U32(uint32 (6 + body.Length)); ww.Bytes body
                id, ww.ToArray()
            | 1020 ->
                let c = Array.copy c
                let mutable o = 15
                while o + 10 < c.Length do
                    let t = int (BitConverter.ToUInt16(c, o)) in let sz = int (BitConverter.ToUInt32(c, o + 2))
                    match t, frame with
                    | 23, Some(fx, fw) ->
                        let tw = text |> Seq.sumBy (fun ch -> if "MWmwМШЩЖЮмшщжю".Contains ch then charWidth * 1.45 else charWidth)
                        BitConverter.GetBytes(fx + (fw - tw) / 2.0).CopyTo(c, o + 10)
                        BitConverter.GetBytes(tw).CopyTo(c, o + 26)
                    | _ -> ()
                    o <- o + sz
                id, c
            | _ -> id, c)
    vdrAssemble header chunks

/// A copied class with its picture (0x0c) relabelled.
let relabelClass (c: Cls) (text: string) =
    { c with
        Sections =
            c.Sections |> List.map (fun (id, b) ->
                if id = Sec.PICTURE then id, graphicsSec (relabelPicture (graphicsPayload b) text 9.0) else id, b) }

// ───────────────────────────── project.spj / _preload.stt ─────────────────────────────

let writeSpj (root: string) =
    let w = Wr()
    w.Bytes "Ihd"B; w.U8 0uy; w.Str root; w.U8 0uy; w.U8 0uy
    w.ToArray()

let readSpjRoot (d: byte[]) =
    if d.Length >= 6 && d.[0] = byte 'I' && d.[1] = byte 'h' then
        if d.[2] = byte 'd' then Some(Rd(d, 4).Str())
        else
            // kind 'f': u16 count, records (u16 size …), then u16 + root name
            let r = Rd(d, 4)
            let n = int (r.U16())
            for _ in 1 .. n do let sz = int (r.U16()) in r.Pos <- r.Pos + sz
            r.U16() |> ignore
            Some(r.Str())
    else None

// ───────────────────────────── dump ─────────────────────────────

let flagNames (f: uint32) =
    [ if f &&& 0x2u <> 0u then "local"
      if f &&& 0x80u <> 0u then "assigned"
      if f &&& 0x100u <> 0u then "in"
      if f &&& 0x200u <> 0u then "out"
      if f &&& 0x400u <> 0u then "inout" ] |> String.concat ","

let dumpCls (path: string) =
    let d = File.ReadAllBytes path
    let c = parseCls d
    printfn "═══ %s  class \"%s\"  v%x  %d bytes" (Path.GetFileName path) c.Name c.Version d.Length
    printfn "  sections: %s" (String.Join(" ", c.Sections |> List.map (fun (id, b) -> sprintf "%s(0x%02x,%d)" (Sec.name id) id b.Length)))
    for id, b in c.Sections do
        match id with
        | 0x0f ->
            for v in readVars b do
                printfn "  var %-8s %-16s flags=0x%05x %s%s%s" v.Type v.Name v.Flags (flagNames v.Flags)
                    (if v.Default <> "" then sprintf " default=\"%s\"" v.Default else "")
                    (if v.Descr <> "" then sprintf " // %s" v.Descr else "")
        | 0x0a -> printfn "  text:\n%s" (String.Join("\n", (strBody b).Split("\r\n") |> Array.map (fun l -> "    | " + l)))
        | 0x0e -> printfn "  description: %s" (strBody b)
        | 0x16 -> printfn "  icon file: %s" (strBody b)
        | 0x14 -> printfn "  icon index: %d" (BitConverter.ToUInt16(b, 0))
        | 0x04 -> printfn "  class flags: 0x%x" (BitConverter.ToUInt32(b, 0))
        | 0x15 -> printfn "  timestamp: 0x%08x" (BitConverter.ToUInt32(b, 0))
        | 0x0d -> printfn "  bytecode: %d words" (BitConverter.ToUInt32(b, 0))
        | 0x11 ->
            for ch in readChildren c.Version b do
                printfn "  child #%-4d %-20s at (%g,%g)%s flags=%d" ch.Handle ch.Class ch.X ch.Y
                    (if ch.Inst <> "" then sprintf " name=\"%s\"" ch.Inst else "") ch.CFlags
        | 0x07 ->
            for l in readLinks b do
                printfn "  link #%-4d %d → %d flags=0x%x res=%d  %s" l.Own l.Src l.Dst l.LFlags l.Reserved
                    (String.Join(", ", l.Pairs |> List.map (fun (a, b) -> a + "→" + b)))
        | 0x08 | 0x09 | 0x0c ->
            printfn "  %s:\n%s" (Sec.name id) (summariseVdr (graphicsPayload b))
        | _ -> ()
    // consistency: index offsets
    for off, id in c.Index do
        let p = int off + 6
        if p + 2 > d.Length || int (BitConverter.ToUInt16(d, p)) <> id then printfn "  !! index entry 0x%02x @%d does not match" id p

let rec dump (path: string) =
    if Directory.Exists path then
        let spj = Directory.GetFiles(path, "*.spj")
        for s in spj do
            printfn "═══ %s  root class: %A" (Path.GetFileName s) (readSpjRoot (File.ReadAllBytes s))
        for f in Directory.GetFiles(path) |> Array.filter (fun f -> f.EndsWith(".cls", StringComparison.OrdinalIgnoreCase)) |> Array.sort do
            try (if FileInfo(f).Length > 0L then dumpCls f else printfn "═══ %s  (empty file)" (Path.GetFileName f))
            with e -> printfn "═══ %s  !! %s" (Path.GetFileName f) e.Message
    elif path.EndsWith(".spj", StringComparison.OrdinalIgnoreCase) then
        printfn "root class: %A" (readSpjRoot (File.ReadAllBytes path))
    else dumpCls path

let check (path: string) =
    let mutable bad = 0
    for f in Directory.GetFiles(path, "*.*", SearchOption.AllDirectories) do
        if f.EndsWith(".cls", StringComparison.OrdinalIgnoreCase) && FileInfo(f).Length > 0L then
            try
                let d = File.ReadAllBytes f
                let c = parseCls d
                let again = writeCls c
                let same = again = d
                if not same then
                    printfn "≠ %s (%s): re-serialised %d vs %d bytes" (Path.GetFileName f) c.Name again.Length d.Length
                    bad <- bad + 1
            with e -> printfn "!! %s: %s" f e.Message; bad <- bad + 1
    printfn "check: %d problem file(s)" bad


// ───────────────────────────── gen: spec.json → Stratum 2000 project ─────────────────────────────
//
// spec.json:
// { "root": "Main",
//   "classes": [
//     { "name": "Main",                               // class (image) name, unique, ASCII or Cyrillic
//       "text": "FLOAT x\r\nx := x + 1",              // model text (\n or \r\n), optional
//       "description": "…",                           // optional
//       "icon": { "file": "system.dbm", "index": 0 }, // optional icon from a standard .dbm sheet
//       "vars": [ { "name": "x", "default": "0", "description": "…" } ],   // optional metadata
//       "children": [ { "id": "c1", "class": "C2K", "name": "", "x": 100, "y": 40, "icon": {…} } ],
//       "links": [ { "from": "c1", "to": "c2", "vars": [["Tk", "T"]] },
//                  { "from": "c1", "to": "@",  "vars": [["Tk", "Tout"]], "pad": [0, 0] } ] } ] }
//
// "@" (or "") in a link means the class itself (its own variables, drawn through a VARPOINT pad).
// "icon" on a child is only needed for library classes (LGSpace, NumberView…) that are not in the spec.

type ChildSpec = { Id: string; Class: string; Inst: string; X: float; Y: float; Icon: (string * int) option
                   /// size of the picture that replaces the icon at run time (link lines attach to its centre)
                   W: float; H: float }
type LinkSpec = { From: string; To: string; Pairs: (string * string) list; Pad: (float * float) option; ShowWire: bool }
type VarSpec = { VName: string; VDefault: string; VDescr: string }
type ClassSpec =
    { CName: string; Text: string; Descr: string; Icon: (string * int) option
      Vars: VarSpec list; Children: ChildSpec list; Links: LinkSpec list
      /// copy this class from an existing .cls (all sections kept: picture, icon, bytecode); CName renames it
      CopyFrom: string option
      /// for copied classes: new text for the strings of the picture (e.g. the letter in a VAR square)
      PictureText: string option
      /// draw a visible copy of every link line (link polylines themselves are hidden in model windows)
      DrawWires: bool
      Labels: SchemeLabel list
      Shapes: SchemeShape list
      LinkColor: uint32
      /// "straight" (default) or "ortho": vertical–horizontal–vertical wires, top-down
      Route: string }

let private str (n: JsonNode) (k: string) (d: string) =
    match n.[k] with null -> d | v -> v.GetValue<string>()
let private num (n: JsonNode) (k: string) (d: float) =
    match n.[k] with null -> d | v -> v.GetValue<float>()
let private arr (n: JsonNode) (k: string) =
    match n.[k] with null -> [] | v -> v.AsArray() |> Seq.toList
let private icon (n: JsonNode) =
    match n.["icon"] with
    | null -> None
    | i -> Some(str i "file" "system.dbm", int (num i "index" 0.0))

let parseSpec (json: string) =
    let doc = JsonNode.Parse(json, documentOptions = JsonDocumentOptions(CommentHandling = JsonCommentHandling.Skip, AllowTrailingCommas = true))
    let classes =
        [ for c in arr doc "classes" ->
            { CName = str c "name" ""
              Text = str c "text" ""
              Descr = str c "description" ""
              Icon = icon c
              Vars = [ for v in arr c "vars" -> { VName = str v "name" ""; VDefault = str v "default" ""; VDescr = str v "description" "" } ]
              Children =
                [ for ch in arr c "children" ->
                    let cl = str ch "class" ""
                    let inst = str ch "name" ""
                    { Id = str ch "id" (if inst <> "" then inst else cl); Class = cl; Inst = inst
                      X = num ch "x" 0.0; Y = num ch "y" 0.0; Icon = icon ch
                      W = num ch "w" 32.0; H = num ch "h" 32.0 } ]
              Links =
                [ for l in arr c "links" ->
                    { From = str l "from" "@"; To = str l "to" "@"
                      ShowWire = (match l.["wire"] with null -> true | b -> b.GetValue<bool>())
                      Pairs = [ for p in arr l "vars" -> let a = p.AsArray() in a.[0].GetValue<string>(), a.[1].GetValue<string>() ]
                      Pad = match l.["pad"] with null -> None | p -> let a = p.AsArray() in Some(a.[0].GetValue<float>(), a.[1].GetValue<float>()) } ]
              CopyFrom = match c.["copyFrom"] with null -> None | v -> Some(v.GetValue<string>())
              PictureText = match c.["pictureText"] with null -> None | v -> Some(v.GetValue<string>())
              DrawWires = (match c.["drawWires"] with null -> false | b -> b.GetValue<bool>())
              Labels =
                [ for l in arr c "labels" ->
                    { Text = str l "text" ""; LX = num l "x" 0.0; LY = num l "y" 0.0; Name = str l "name" ""
                      Size = int (num l "size" 12.0); Bold = (match l.["bold"] with null -> false | b -> b.GetValue<bool>())
                      Color = uint32 (num l "color" 0.0) } ]
              Shapes =
                [ for s in arr c "shapes" ->
                    { SName = str s "name" ""
                      Pts = [ for p in arr s "points" -> let a = p.AsArray() in a.[0].GetValue<float>(), a.[1].GetValue<float>() ]
                      Fill = int64 (num s "fill" -1.0); Line = uint32 (num s "line" 0.0); Width = int (num s "width" 1.0) } ]
              LinkColor = uint32 (num c "linkColor" 255.0)
              Route = str c "route" "straight" } ]
    str doc "root" (match classes with c :: _ -> c.CName | [] -> ""), classes

// ── text analysis: declarations, assignments ──

let private stripComments (text: string) =
    let noStrings = RegularExpressions.Regex.Replace(text, "\"[^\"\\r\\n]*\"", "\"\"")
    RegularExpressions.Regex.Replace(noStrings, "//[^\\r\\n]*", "")

let private typeWords = set [ "FLOAT"; "STRING"; "HANDLE"; "COLORREF"; "INTEGER"; "WORD"; "BYTE"; "POINTER" ]

/// Declarations in text order: name → (TYPE, modifiers)
let declarations (text: string) =
    let t = stripComments text
    [ for line in t.Split([| '\n' |]) do
        let m = RegularExpressions.Regex.Match(line.Trim(), @"^(\w+)((?:\s+(?:local|parameter|nosave))*)\s+([\w\s,]+)$", RegularExpressions.RegexOptions.IgnoreCase)
        if m.Success && typeWords.Contains(m.Groups.[1].Value.ToUpperInvariant()) then
            let mods = m.Groups.[2].Value.ToLowerInvariant()
            for n in m.Groups.[3].Value.Split([| ','; ' '; '\t' |], StringSplitOptions.RemoveEmptyEntries) do
                yield n, (m.Groups.[1].Value.ToUpperInvariant(), mods) ]

/// Variable flags exactly as the original editor sets them (verified on ~3 300 variables):
/// 0x20000 always · 0x80 assigned in text (x := …) · 0x2 local · 0x200 parameter.
let varFlags (text: string) (name: string) =
    let t = stripComments text
    let assigned = RegularExpressions.Regex.IsMatch(t, @"(?<![\w.])" + RegularExpressions.Regex.Escape name + @"\s*:=", RegularExpressions.RegexOptions.IgnoreCase)
    let mods = declarations text |> List.tryFind (fun (n, _) -> String.Equals(n, name, StringComparison.OrdinalIgnoreCase)) |> Option.map (snd >> snd) |> Option.defaultValue ""
    0x20000u ||| (if assigned then 0x80u else 0u) ||| (if mods.Contains "local" then 0x2u else 0u) ||| (if mods.Contains "parameter" then 0x200u else 0u)

let crlf (s: string) = s.Replace("\r\n", "\n").Replace("\n", "\r\n")

// ── Stratum 2000 rule: a function that returns a value must not be called as a bare statement ──
// (`SetClientSize(...)` alone leaves its result on the VM stack → «Ошибка в виртуальной машине.
// Неправильная работа со стеком»). Write `ret := SetClientSize(...)`. Void functions
// (ShowObject2d, RegisterObject, SetVar …) are fine. Return types come from Stratum Modern's functions.json.
let returningFunctions =
    lazy
        (let home = Environment.GetFolderPath Environment.SpecialFolder.UserProfile
         let path = Path.Combine(home, "stratum-modern", "docs", "lang", "functions.json")
         if not (File.Exists path) then Set.empty
         else
             let doc = JsonNode.Parse(File.ReadAllText path)
             [ for f in doc.AsArray() do
                 let overloads = f.["overloads"].AsArray() |> Seq.toList
                 // only when every overload returns something (some names have void + value overloads)
                 if not overloads.IsEmpty && overloads |> List.forall (fun o -> match o.["ret"] with null -> false | r -> r.GetValue<string>() <> "") then
                     yield f.["name"].GetValue<string>().ToUpperInvariant() ]
             |> Set.ofList)

/// Class names that exist in Stratum 2000's standard library folders. A project class with the same
/// name is shadowed by (or mixed with) the library class — seen in practice with "Window".
let libraryClassNames =
    Collections.Generic.HashSet<string>([ "WINDOW"; "BUTTON"; "LGSPACE"; "NUMBERVIEW"; "HSLIDER"; "VSLIDER"; "EDIT"; "CHECKBOX"; "LISTBOX"; "COMBOBOX"; "TIMER"; "SPACE"; "PICTURE"; "TEXT"; "GRAPH"; "TABLE" ])

let bareValueCalls (text: string) =
    let t = stripComments text
    [ for line in t.Split('\n') do
        for stmt in line.Split(';') do
            let st = stmt.Trim()
            let m = RegularExpressions.Regex.Match(st, @"^(\w+)\s*\(")
            if m.Success && returningFunctions.Value.Contains(m.Groups.[1].Value.ToUpperInvariant()) then yield st ]

// ── compiler bridge ──

let findStratumCli (explicitPath: string option) =
    let candidates =
        [ yield! Option.toList explicitPath
          match Environment.GetEnvironmentVariable "STRATUM_CLI" with null | "" -> () | p -> yield p
          let home = Environment.GetFolderPath Environment.SpecialFolder.UserProfile
          for root in [ home; "/tmp"; Directory.GetCurrentDirectory() ] do
              yield Path.Combine(root, "stratum-modern", "core", "target", "release", "stratum")
              yield Path.Combine(root, "stratum-modern", "core", "target", "release", "stratum.exe")
          for dir in (Environment.GetEnvironmentVariable "PATH" |> Option.ofObj |> Option.defaultValue "").Split(Path.PathSeparator) do
              yield Path.Combine(dir, "stratum"); yield Path.Combine(dir, "stratum.exe") ]
    candidates |> List.tryFind File.Exists

let private jstr (s: string) = JsonValue.Create(s) :> JsonNode
let private jnum (v: float) = JsonValue.Create(v) :> JsonNode
let private jarr (xs: JsonNode seq) = JsonArray(Array.ofSeq xs) :> JsonNode
let private jobj (kv: (string * JsonNode) list) = let o = JsonObject() in (for k, v in kv do o.[k] <- v); o :> JsonNode

/// Run the Stratum Modern compiler over a temporary native project; returns class name → (vars, bytecode body).
let compileWithStratum (cli: string) (root: string) (classes: (ClassSpec * Var list * Child list * Link list) list) =
    let tmp = Path.Combine(Path.GetTempPath(), "stratumgen-" + string (Guid.NewGuid()))
    let src = Path.Combine(tmp, "native")
    let out = Path.Combine(tmp, "s2000")
    Directory.CreateDirectory(Path.Combine(src, "classes")) |> ignore
    let stem i = sprintf "c%03d" i
    let project =
        jobj [ "format", jstr "stratum-modern/1"; "root", jstr root; "properties", jarr []; "variables", jarr []; "libraries", jarr []
               "classes", jarr [ for i, (c, _, _, _) in List.indexed classes -> jobj [ "name", jstr c.CName; "file", jstr (stem i) ] ] ]
    File.WriteAllText(Path.Combine(src, "project.json"), project.ToJsonString())
    for i, (c, vars, kids, links) in List.indexed classes do
        let j =
            jobj [ "name", jstr c.CName; "description", jstr ""
                   "vars", jarr [ for v in vars -> jobj [ "name", jstr v.Name; "type", jstr v.Type; "default", jstr v.Default; "description", jstr ""; "flags", jnum (float v.Flags) ] ]
                   "children", jarr [ for k in kids -> jobj [ "class", jstr k.Class; "handle", jnum (float k.Handle); "name", jstr k.Inst; "x", jnum k.X; "y", jnum k.Y; "flags", jnum 0.0 ] ]
                   "links", jarr [ for l in links -> jobj [ "handle", jnum (float l.Own); "source", jnum (float l.Src); "target", jnum (float l.Dst); "flags", jnum 0.0;
                                                              "vars", jarr [ for a, b in l.Pairs -> jarr [ jstr a; jstr b ] ] ] ] ]
        File.WriteAllText(Path.Combine(src, "classes", stem i + ".strat.json"), j.ToJsonString())
        File.WriteAllText(Path.Combine(src, "classes", stem i + ".strat"), c.Text.Replace("\r\n", "\n"))
    let psi = Diagnostics.ProcessStartInfo(cli, [ "convert"; src; out; "--to"; "stratum2000" ], RedirectStandardOutput = true, RedirectStandardError = true)
    use p = Diagnostics.Process.Start psi
    let so = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd()
    p.WaitForExit()
    if p.ExitCode <> 0 then failwithf "stratum convert failed:\n%s" so
    let result =
        Directory.GetFiles(out, "*.cls")
        |> Array.map (fun f ->
            let c = parseCls (File.ReadAllBytes f)
            c.Name, (section Sec.VARS c |> Option.map readVars |> Option.defaultValue [], section Sec.CODE c))
        |> Map.ofArray
    try Directory.Delete(tmp, true) with _ -> ()
    result

// ── build one class ──

/// Stratum file names: first 4 characters of the class name + 4 digits (e.g. "C2Ku3663.cls").
/// The environment finds classes by the name stored inside, so any unique name works.
let clsFileName (used: Collections.Generic.HashSet<string>) (name: string) (rnd: Random) =
    // ASCII only: Stratum is an ANSI program, so non-Latin file names depend on the Windows code page
    let head = name.Substring(0, min 4 name.Length)
    let ascii = head <> "" && head |> Seq.forall (fun ch -> ch < '\u0080' && (Char.IsLetterOrDigit ch || ch = '_'))
    let prefix = if ascii then (head + "____").Substring(0, 4) else "Stra"
    let rec pick () =
        let f = sprintf "%s%04d.cls" prefix (rnd.Next 10000)
        if used.Add(f.ToLowerInvariant()) then f else pick ()
    pick ()

let generate (specPath: string) (outDir: string) (cliPath: string option) (noCompile: bool) =
    let root, specs = parseSpec (File.ReadAllText specPath)
    if specs.IsEmpty then failwith "spec has no classes"
    let byName = specs |> List.map (fun c -> c.CName.ToUpperInvariant(), c) |> Map.ofList
    let warn = ResizeArray<string>()
    // classes reused verbatim from existing .cls files (paths relative to the spec)
    let specDir = Path.GetDirectoryName(Path.GetFullPath specPath)
    let copied =
        specs
        |> List.choose (fun c ->
            c.CopyFrom |> Option.map (fun f ->
                let path = if Path.IsPathRooted f then f else Path.Combine(specDir, f)
                let src = parseCls (File.ReadAllBytes path)
                // "vars" on a copied class override default values / descriptions in its table
                let src =
                    if c.Vars.IsEmpty then src
                    else
                        let fix (v: Var) =
                            match c.Vars |> List.tryFind (fun m -> String.Equals(m.VName, v.Name, StringComparison.OrdinalIgnoreCase)) with
                            | Some m -> { v with Default = m.VDefault; Descr = (if m.VDescr <> "" then m.VDescr else v.Descr) }
                            | None -> v
                        { src with Sections = src.Sections |> List.map (fun (id, body) -> if id = Sec.VARS then id, writeVars (readVars body |> List.map fix) else id, body) }
                let cc = { src with Name = c.CName }
                c.CName.ToUpperInvariant(), (match c.PictureText with Some t -> relabelClass cc t | None -> cc)))
        |> Map.ofList

    // 1. variable tables from declarations + metadata (the compiler appends undeclared ones)
    let baseVars (c: ClassSpec) =
        let decl = declarations c.Text
        let meta n = c.Vars |> List.tryFind (fun v -> String.Equals(v.VName, n, StringComparison.OrdinalIgnoreCase))
        let fromDecl =
            [ for n, (ty, _) in decl ->
                let m = meta n
                { Name = n; Type = ty; Flags = varFlags c.Text n
                  Default = m |> Option.map (fun m -> m.VDefault) |> Option.defaultValue ""
                  Descr = m |> Option.map (fun m -> m.VDescr) |> Option.defaultValue "" } ]
        let extra =
            [ for v in c.Vars do
                if not (fromDecl |> List.exists (fun d -> String.Equals(d.Name, v.VName, StringComparison.OrdinalIgnoreCase))) then
                    { Name = v.VName; Type = "FLOAT"; Flags = varFlags c.Text v.VName; Default = v.VDefault; Descr = v.VDescr } ]
        fromDecl @ extra

    // 2. scheme: handles, children, links, graphics
    let layout (c: ClassSpec) =
        let kids = c.Children |> List.mapi (fun i k -> k, 2 * i + 2)          // group handle; bitmap = handle-1
        let handleOf (id: string) =
            if id = "" || id = "@" then 0
            else
                match kids |> List.tryFind (fun (k, _) -> k.Id = id) with
                | Some(_, h) -> h
                | None -> failwithf "class %s: link refers to unknown child id \"%s\"" c.CName id
        let mutable next = 2 * kids.Length + 1
        let alloc () = let h = next in next <- next + 1; h
        let center (id: string) =
            let k, _ = kids |> List.find (fun (k, _) -> k.Id = id)
            k.X + k.W / 2.0, k.Y + k.H / 2.0
        let halfH (id: string) = if id = "" || id = "@" then 8.0 else (kids |> List.find (fun (k, _) -> k.Id = id) |> fst).H / 2.0
        let route (x1: float, y1: float) (x2: float, y2: float) toId =
            if c.Route = "ortho" && abs (x1 - x2) > 0.5 then
                // down from the source, across just above the target, down into it
                let my = if y2 > y1 then max (y1 + 2.0) (y2 - halfH toId - 6.0) else y1
                [ (x1, y1); (x1, my); (x2, my); (x2, y2) ]
            else [ (x1, y1); (x2, y2) ]
        let minX = if kids.IsEmpty then 0.0 else kids |> List.map (fun (k, _) -> k.X) |> List.min
        let minY = if kids.IsEmpty then 0.0 else kids |> List.map (fun (k, _) -> k.Y) |> List.min
        let pads = ResizeArray<SchemePad>()
        let lines = ResizeArray<SchemeLine>()
        let links =
            [ for l in c.Links do
                let s, t = handleOf l.From, handleOf l.To
                if s = 0 && t = 0 then failwithf "class %s: a link needs at least one child end" c.CName
                // a pad for the class-side end
                // the link record's "reserved" word is the handle of that pad (VARPOINT bitmap);
                // 0 there makes Stratum 2000 crash while loading the project
                let padEnd, padHandle =
                    if s = 0 || t = 0 then
                        let px, py = l.Pad |> Option.defaultValue (minX - 96.0, minY + 48.0 * float pads.Count)
                        let ph = alloc ()
                        pads.Add { PHandle = ph; PX = px; PY = py }
                        Some(px + 16.0, py + 16.0), ph
                    else None, 0
                let pFrom = if s = 0 then padEnd.Value else center l.From
                let pTo = if t = 0 then padEnd.Value else center l.To
                let own = alloc ()
                lines.Add { LHandle = own; Points = route pFrom pTo l.To; Wire = l.ShowWire }
                yield { Src = s; Dst = t; Own = own; LFlags = 0u; Reserved = padHandle; Pairs = l.Pairs } ]
        let children = [ for k, h in kids -> { Class = k.Class; Handle = h; Inst = k.Inst; X = k.X; Y = k.Y; CFlags = 0uy } ]
        let icons =
            [ for k, h in kids ->
                let f, i =
                    match k.Icon with
                    | Some ic -> ic
                    | None ->
                        match byName.TryFind(k.Class.ToUpperInvariant()) |> Option.bind (fun cs -> cs.Icon) with
                        | Some ic -> ic
                        | None ->
                            match copied.TryFind(k.Class.ToUpperInvariant()) with
                            | Some cc ->
                                (section Sec.ICONFILE cc |> Option.map strBody |> Option.defaultValue "system.dbm"),
                                (section Sec.ICONIDX cc |> Option.map (fun b -> int (BitConverter.ToUInt16(b, 0))) |> Option.defaultValue 0)
                            | None -> if byName.ContainsKey(k.Class.ToUpperInvariant()) then ("system.dbm", 0) else ("default.dbm", 0)
                { Handle = h; X = k.X; Y = k.Y; Dbm = f; IconIndex = i } ]
        children, links,
        (if kids.IsEmpty && c.Labels.IsEmpty && c.Shapes.IsEmpty then None
         else Some(buildSchemeVdrEx icons (List.ofSeq pads) (List.ofSeq lines) c.Labels c.Shapes c.LinkColor c.DrawWires))

    let built = [ for c in specs -> let ch, ln, vdr = layout c in c, baseVars c, ch, ln, vdr ]

    // link sanity check against own classes
    for c, vars, ch, ln, _ in built do
        let varsOf h =
            if h = 0 then Some(vars |> List.map (fun v -> v.Name))
            else
                let k = ch |> List.find (fun k -> k.Handle = h)
                match copied.TryFind(k.Class.ToUpperInvariant()) with
                | Some cc -> Some(section Sec.VARS cc |> Option.map readVars |> Option.defaultValue [] |> List.map (fun v -> v.Name))
                | None ->
                built |> List.tryFind (fun (cs, _, _, _, _) -> String.Equals(cs.CName, k.Class, StringComparison.OrdinalIgnoreCase))
                |> Option.map (fun (cs, vs, _, _, _) -> (vs |> List.map (fun v -> v.Name)) @ (declarations cs.Text |> List.map fst))
        for l in ln do
            for a, b in l.Pairs do
                for h, n in [ l.Src, a; l.Dst, b ] do
                    match varsOf h with
                    | Some names when not (names |> List.exists (fun x -> String.Equals(x, n, StringComparison.OrdinalIgnoreCase))) ->
                        warn.Add(sprintf "%s: link #%d uses \"%s\", which is not declared in the %s class" c.CName l.Own n (if h = 0 then "parent" else "child"))
                    | _ -> ()
        if libraryClassNames.Contains(c.CName.ToUpperInvariant()) then
            warn.Add(sprintf "%s: this name is also a Stratum 2000 library class — the library one shadows it at run time (VM stack errors); pick a unique name" c.CName)
        for call in bareValueCalls c.Text do
            warn.Add(sprintf "%s: «%s» — the function returns a value; Stratum 2000 needs `ret := …` here (stack error at run time)" c.CName call)
        for k in ch do
            if not (byName.ContainsKey(k.Class.ToUpperInvariant())) then
                warn.Add(sprintf "%s: child \"%s\" is not in the spec — it must come from the Stratum library" c.CName k.Class)

    // 3. bytecode
    let compiled =
        if noCompile then Map.empty
        else
            match findStratumCli cliPath with
            | Some cli -> compileWithStratum cli root [ for c, v, ch, ln, _ in built do if c.CopyFrom.IsNone then yield c, v, ch, ln ]
            | None -> failwith "Stratum Modern CLI not found (build github.com/Lunch418/stratum core, or pass --stratum PATH / set STRATUM_CLI; --no-compile skips bytecode)"

    // 4. write
    Directory.CreateDirectory outDir |> ignore
    let used = Collections.Generic.HashSet<string>()
    // regenerating into an existing project: overwrite each class in its old file, never leave a duplicate
    let existing =
        Directory.GetFiles(outDir)
        |> Array.filter (fun f -> f.EndsWith(".cls", StringComparison.OrdinalIgnoreCase) && FileInfo(f).Length > 0L)
        |> Array.choose (fun f -> try Some((parseCls (File.ReadAllBytes f)).Name.ToUpperInvariant(), Path.GetFileName f) with _ -> None)
        |> Map.ofArray
    for KeyValue(_, f) in existing do used.Add(f.ToLowerInvariant()) |> ignore
    let rnd = Random(root |> Seq.fold (fun h ch -> (h * 31 + int ch) &&& 0x7fffffff) 17)
    let stamp = uint32 (DateTimeOffset.UtcNow.ToUnixTimeSeconds())
    for c, vars0, children, links, vdr in built do
      match copied.TryFind(c.CName.ToUpperInvariant()) with
      | Some cc ->
        let file = match existing.TryFind(c.CName.ToUpperInvariant()) with Some f -> f | None -> clsFileName used c.CName rnd
        File.WriteAllBytes(Path.Combine(outDir, file), writeCls cc)
        printfn "  %-14s %-24s copied from %s" file c.CName (Path.GetFileName c.CopyFrom.Value)
      | None ->
          let vars, code =
              match compiled.TryFind c.CName with
              | Some(cvars, code) ->
                  // compiler order is authoritative (bytecode addresses variables by index)
                  let meta = vars0 |> List.map (fun v -> v.Name.ToUpperInvariant(), v) |> Map.ofList
                  [ for v in cvars ->
                      match meta.TryFind(v.Name.ToUpperInvariant()) with
                      | Some m -> { v with Default = m.Default; Descr = m.Descr; Flags = varFlags c.Text v.Name }
                      | None -> { v with Flags = varFlags c.Text v.Name } ], code
              | None ->
                  if not noCompile && c.Text.Trim() <> "" then warn.Add(sprintf "%s: compiler produced no bytecode — check the text" c.CName)
                  vars0, None
          let code = if c.Text.Trim() = "" then None else code
          let iconFile, iconIdx = c.Icon |> Option.defaultValue ("system.dbm", 0)
          let sections =
              [ if not vars.IsEmpty then Sec.VARS, writeVars vars
                if not links.IsEmpty then Sec.LINKS, writeLinks links
                if not children.IsEmpty then Sec.CHILDREN, writeChildren children
                match vdr with Some v -> Sec.SCHEMEGFX, graphicsSec v | None -> ()
                if c.Text.Trim() <> "" then Sec.TEXT, strSec (crlf c.Text)
                if c.Descr <> "" then Sec.DESCR, strSec (crlf c.Descr)
                if not children.IsEmpty then Sec.FLAGS, u32Sec 0x10u
                if iconIdx <> 0 then Sec.ICONIDX, u16Sec iconIdx
                Sec.ICONFILE, strSec iconFile
                match code with Some b -> Sec.CODE, b | None -> ()
                Sec.STAMP, u32Sec stamp ]
          let cls = { Version = 0x3003u; Name = c.CName; Sections = sections; Index = [] }
          let file = match existing.TryFind(c.CName.ToUpperInvariant()) with Some f -> f | None -> clsFileName used c.CName rnd
          File.WriteAllBytes(Path.Combine(outDir, file), writeCls cls)
          printfn "  %-14s %-24s vars=%d children=%d links=%d bytecode=%s" file c.CName vars.Length children.Length links.Length
              (match code with Some b -> sprintf "%d words" (BitConverter.ToUInt32(b, 0)) | None -> "none")
    File.WriteAllBytes(Path.Combine(outDir, "project.spj"), writeSpj root)
    printfn "project.spj → root \"%s\"; %d classes written to %s" root specs.Length outDir
    for w in Seq.distinct warn do eprintfn "warning: %s" w

// ───────────────────────────── extract: existing project → spec.json ─────────────────────────────
// Lossy by design: model text, variables, children, links and icons survive; pictures (0x0c),
// custom icons (0x08), decorative scheme objects (labels, frames) and saved states do not.

let extract (dir: string) (outSpec: string) =
    let classes =
        Directory.GetFiles(dir)
        |> Array.filter (fun f -> f.EndsWith(".cls", StringComparison.OrdinalIgnoreCase) && FileInfo(f).Length > 0L)
        |> Array.choose (fun f -> try Some(parseCls (File.ReadAllBytes f)) with _ -> None)
        |> Array.sortBy (fun c -> c.Name)
    let root =
        Directory.GetFiles(dir, "*.spj") |> Array.tryHead |> Option.bind (File.ReadAllBytes >> readSpjRoot)
        |> Option.defaultValue (if classes.Length > 0 then classes.[0].Name else "")
    let classJson (c: Cls) =
        let kids = section Sec.CHILDREN c |> Option.map (readChildren c.Version) |> Option.defaultValue []
        let ids = Collections.Generic.Dictionary<int, string>()
        let used = Collections.Generic.HashSet<string>()
        for k in kids do
            let baseId = if k.Inst <> "" then k.Inst else k.Class
            let mutable id = baseId
            let mutable n = 2
            while not (used.Add id) do id <- sprintf "%s_%d" baseId n; n <- n + 1
            ids.[k.Handle] <- id
        let idOf h = if h = 0 then "@" else (match ids.TryGetValue h with | true, v -> v | _ -> sprintf "?%d" h)
        let iconFile = section Sec.ICONFILE c |> Option.map strBody
        let iconIdx = section Sec.ICONIDX c |> Option.map (fun b -> int (BitConverter.ToUInt16(b, 0))) |> Option.defaultValue 0
        let vars = section Sec.VARS c |> Option.map readVars |> Option.defaultValue []
        jobj [ "name", jstr c.Name
               "text", jstr (section Sec.TEXT c |> Option.map strBody |> Option.defaultValue "")
               if section Sec.DESCR c |> Option.isSome then "description", jstr (strBody (section Sec.DESCR c).Value)
               match iconFile with Some f -> "icon", jobj [ "file", jstr f; "index", jnum (float iconIdx) ] | None -> ()
               let meta = vars |> List.filter (fun v -> v.Default <> "" || v.Descr <> "")
               if not meta.IsEmpty then "vars", jarr [ for v in meta -> jobj [ "name", jstr v.Name; "default", jstr v.Default; "description", jstr v.Descr ] ]
               if not kids.IsEmpty then
                   "children", jarr [ for k in kids -> jobj [ "id", jstr (idOf k.Handle); "class", jstr k.Class; "name", jstr k.Inst; "x", jnum k.X; "y", jnum k.Y ] ]
               match section Sec.LINKS c |> Option.map readLinks with
               | Some ls when not ls.IsEmpty ->
                   "links", jarr [ for l in ls -> jobj [ "from", jstr (idOf l.Src); "to", jstr (idOf l.Dst); "vars", jarr [ for a, b in l.Pairs -> jarr [ jstr a; jstr b ] ] ] ]
               | _ -> () ]
    let spec = jobj [ "root", jstr root; "classes", jarr [ for c in classes -> classJson c ] ]
    File.WriteAllText(outSpec, spec.ToJsonString(JsonSerializerOptions(WriteIndented = true, Encoder = Text.Encodings.Web.JavaScriptEncoder.UnsafeRelaxedJsonEscaping)))
    printfn "extracted %d classes (root \"%s\") → %s" classes.Length root outSpec

// ───────────────────────────── entry ─────────────────────────────

let args = fsi.CommandLineArgs |> Array.toList |> List.tail
let opt name = args |> List.tryFindIndex ((=) name) |> Option.map (fun i -> args.[i + 1])
match args with
| "dump" :: p :: _ -> dump p
| "check" :: p :: _ -> check p
| "extract" :: dir :: out :: _ -> extract dir out
| "gen" :: spec :: out :: _ -> generate spec out (opt "--stratum") (List.contains "--no-compile" args)
| _ ->
    eprintfn "usage:\n  dotnet fsi stratum.fsx dump <file.cls|project-folder>\n  dotnet fsi stratum.fsx check <folder>\n  dotnet fsi stratum.fsx extract <project-folder> <spec.json>\n  dotnet fsi stratum.fsx gen <spec.json> <out-folder> [--stratum PATH] [--no-compile]"
    exit 2
