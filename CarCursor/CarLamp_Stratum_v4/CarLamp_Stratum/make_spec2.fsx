open System
open System.Text.Json.Nodes
open System.IO

// ───────────── JSON helpers ─────────────
let rgb r g b = int64 ((b <<< 16) ||| (g <<< 8) ||| r)
let jstr (s: string) = JsonValue.Create s :> JsonNode
let jnum (x: float) = JsonValue.Create x :> JsonNode
let jbool (b: bool) = JsonValue.Create b :> JsonNode
let jobj kv = let o = JsonObject() in (for (k: string), (v: JsonNode) in kv do o.[k] <- v); o :> JsonNode
let jarr (xs: JsonNode list) = let a = JsonArray() in (for x in xs do a.Add x); a :> JsonNode
let pts (ps: (float * float) list) = jarr [ for x, y in ps -> jarr [ jnum x; jnum y ] ]
let env (n: string) (d: float) = match Environment.GetEnvironmentVariable n with null | "" -> d | s -> float s
let f (x: float) = x.ToString("0.######", Globalization.CultureInfo.InvariantCulture)

// ───────────── базовая геометрия машинки (единственный источник правды) ─────────────
let ax, gy = 300.0, 272.0                    // центр машинки по X и линия земли (Y вниз)
let baseBodyW, baseBodyH, baseClear = 330.0, 60.0, 32.0
let baseCabWb, baseCabWt, baseCabH = 180.0, 120.0, 55.0
let baseR = 32.0
let w1off, w2off = 70.0, 260.0               // оси колёс от левого края кузова (при масштабе 1)
let hubK = 0.4
// множители по умолчанию (позиции ползунков при старте); для тестов можно переопределить окружением
let kAll, kBodyW, kBodyH, kCab, kW1, kW2 = env "KALL" 1.0, env "KBW" 1.0, env "KBH" 1.0, env "KCAB" 1.0, env "KW1" 1.0, env "KW2" 1.0

let bodyW = kAll * kBodyW * baseBodyW
let bodyH = kAll * kBodyH * baseBodyH
let bodyX = ax - bodyW / 2.0
let bodyY = gy - kAll * baseClear - bodyH
let cabWb, cabWt, cabH = kAll * kCab * baseCabWb, kAll * kCab * baseCabWt, kAll * kCab * baseCabH
let cabX, cabY = ax, bodyY
let w1r, w2r = kAll * kW1 * baseR, kAll * kW2 * baseR
let w1x, w2x = bodyX + w1off * bodyW / baseBodyW, bodyX + w2off * bodyW / baseBodyW
let w1y, w2y = gy - w1r, gy - w2r
let lampX, lampY = 660.0, 100.0

let circle cx cy r =
    [ for i in 0 .. 32 -> let a = 2.0 * Math.PI * float i / 32.0 in cx + r * cos a, cy + r * sin a ]
let shape name points fill line width =
    jobj [ "name", jstr name; "points", pts points; "fill", jnum (float fill); "line", jnum (float line); "width", jnum (float width) ]
let shapes =
    [ shape "car_cabin" [ cabX - cabWb/2.0, cabY; cabX - cabWt/2.0, cabY - cabH; cabX + cabWt/2.0, cabY - cabH; cabX + cabWb/2.0, cabY; cabX - cabWb/2.0, cabY ] (rgb 150 200 230) 0 2
      shape "car_body"  [ bodyX, bodyY; bodyX + bodyW, bodyY; bodyX + bodyW, bodyY + bodyH; bodyX, bodyY + bodyH; bodyX, bodyY ] (rgb 200 40 40) 0 2
      shape "car_tire1" (circle w1x w1y w1r) (rgb 30 30 30) 0 2
      shape "car_hub1"  (circle w1x w1y (w1r * hubK)) (rgb 190 190 190) 0 2
      shape "car_tire2" (circle w2x w2y w2r) (rgb 30 30 30) 0 2
      shape "car_hub2"  (circle w2x w2y (w2r * hubK)) (rgb 190 190 190) 0 2 ]

// ───────────── ползунки: что они меняют и где стоят в окне ─────────────
// (имя экземпляра, подпись, переменная CarGeometry, x, y в окне, min, max)
let sliderW = 160.0
let sliders =
    [ "Ползунок_Масштаб",   "Общий масштаб машинки", "kAll",   20.0, 350.0, 0.4, 1.2
      "Ползунок_КузовДлина","Кузов: длина",          "kBodyW", 20.0, 398.0, 0.6, 1.4
      "Ползунок_КузовВысота","Кузов: высота",        "kBodyH", 20.0, 446.0, 0.6, 1.4
      "Ползунок_Кабина",    "Кабина: размер",        "kCab",  380.0, 350.0, 0.6, 1.4
      "Ползунок_Колесо1",   "Колесо 1: радиус",      "kW1",   380.0, 398.0, 0.6, 1.4
      "Ползунок_Колесо2",   "Колесо 2: радиус",      "kW2",   380.0, 446.0, 0.6, 1.4 ]

let label (text: string) (x: float) (y: float) (size: int) (bold: bool) (color: int) =
    jobj [ "text", jstr text; "x", jnum x; "y", jnum y; "size", jnum (float size); "bold", jbool bold; "color", jnum (float color) ]
let grey, blue = 0x606060, 0x802000

// ───────────── раскладка схемы (ниже окна, y >= 580; сверху вниз) ─────────────
let slX i = 40.0 + 110.0 * float i
let slY = 660.0
let geoX, geoY = 300.0, 800.0
let partX j = 90.0 + 165.0 * float j
let partY = 940.0
let orX, orY = 350.0, 1080.0
let lampWinW, lampWinH = 720, 490            // клиентская область окна: машинка + панель ползунков

let sliderCaps = [| "Общий масштаб\n(kAll)"; "Кузов:\nдлина (kBodyW)"; "Кузов:\nвысота (kBodyH)"; "Кабина:\nразмер (kCab)"; "Колесо 1:\nрадиус (kW1)"; "Колесо 2:\nрадиус (kW2)" |]
let partCaps = [| "КУЗОВ\n(прямоугольник)"; "КАБИНА\n(трапеция)"; "КОЛЕСО 1\n(круг)"; "КОЛЕСО 2\n(круг)" |]

let labels =
    [ // окно: машинка и лампа
      label "Машинка и лампа: лампа горит, если курсор внутри машинки или на её границе" 20 6 14 true 0
      label "Двигайте курсор над окном. Размеры меняют ползунки внизу (1 = исходный размер)." 20 28 10 false grey
      label "Лампа (из библиотеки Стратума):\nсерая - курсор вне машинки,\nжёлтая - внутри или на границе" 440 58 9 false blue
      // окно: панель ползунков
      label "РАЗМЕРЫ: общий масштаб и отдельные части" 20 296 11 true blue
      label "Общий масштаб меняет всю машинку, остальные ползунки - только свою часть. Число справа = множитель (1 = исходный размер)." 20 311 9 false grey ]
    @ [ for (_, cap, _, x, y, _, _) in sliders -> label cap x (y - 17.0) 9 false 0 ]
    @ [ // схема
      label "СХЕМА: ползунки -> расчёт размеров -> формулы деталей -> ИЛИ -> лампа" 20 580 12 true blue
      label "ed(x) = 1 только при x > 0, поэтому «внутри или на границе» = 1 - ed(f), где f <= 0 внутри детали." 20 598 10 false grey
      label "1. Ползунки (каждый даёт множитель размера, на значке - его имя)" 40 614 10 true blue ]
    @ [ for i in 0 .. 5 -> label sliderCaps.[i] (slX i - 6.0) (slY - 30.0) 9 false 0 ]
    @ [ label "2. РАСЧЁТ РАЗМЕРОВ (CarGeometry)\nразмер = общий масштаб * множитель * база\nкузов по центру, колёса стоят на земле,\nкабина - на кузове, колёса - по длине кузова" 20 (geoY - 4.0) 9 false 0
        label "размеры\n-> рисунок" (geoX + 140.0 - 6.0) (geoY + 36.0) 9 false grey
        label "3. Детали: формулы (внизу страницы)" 20 (partY - 36.0) 10 true blue
        label "размеры деталей" (geoX + 30.0) (partY - 26.0) 8 false grey
        label "inside каждой детали -> ИЛИ" (partX 1 + 24.0) (orY - 34.0) 8 false grey ]
    @ [ for j in 0 .. 3 -> label partCaps.[j] (partX j + 38.0) (partY + 6.0) 8 false 0 ]
    @ [ for j in 0 .. 3 -> label "курсор\nmx, my" (partX j - 46.0) (partY + 36.0) 8 false grey ]
    @ [ label "4. ИЛИ:  out = ed(i1 + i2 + i3 + i4)" 120 (orY + 8.0) 10 true blue
        label "Light = out\n(> 0 - горит)" 684 700 9 false grey
        label "имя окна и\nцвета лампы" 700 676 9 false grey
        label "Формулы блоков: inside = 1, если курсор в детали или на границе (le(a) = 1 - ed(a))" 20 1130 10 true blue
        label "КУЗОВ:   le(|mx-xc| - w/2) * le(|my-yc| - h/2),  xc = x0 + w/2,  yc = y0 + h/2" 20 1148 9 false 0
        label "КАБИНА:  le(yb-h-my) * le(my-yb) * le(|mx-cx| - hw),  hw = (wt + (wb-wt)*(my-yb+h)/h) / 2" 20 1163 9 false 0
        label "КОЛЕСО:  le((mx-cx)^2 + (my-cy)^2 - r^2)" 20 1178 9 false 0 ]

// ───────────── текст корневого имиджа ─────────────
let setVarLines =
    [ for (nm, _, _, x, y, lo, hi) in sliders do
        yield sprintf "  SetVar(\"%s\", \"OrgX\", %s)" nm (f x)
        yield sprintf "  SetVar(\"%s\", \"OrgY\", %s)" nm (f y)
        yield sprintf "  SetVar(\"%s\", \"nvX\", %s)" nm (f (x + sliderW + 28.0))
        yield sprintf "  SetVar(\"%s\", \"nvY\", %s)" nm (f (y + 4.0))
        yield sprintf "  SetVar(\"%s\", \"lo\", %s)" nm (f lo)
        yield sprintf "  SetVar(\"%s\", \"hi\", %s)" nm (f hi) ]

let rootText = String.concat "\n" ([
    "// ===== Машинка и лампа, реагирующая на курсор ====="
    "// Фигуры машинки нарисованы на этом листе: car_body, car_cabin, car_tire1/2, car_hub1/2."
    "// Размерами управляют ползунки (имиджи Ползунок_...): множители -> блок CarGeometry -> размеры деталей."
    "// Блоки-детали по формулам проверяют, попал ли курсор в деталь; блок ИЛИ зажигает лампу."
    "// Этот текст: настраивает ползунки (положение, диапазон), открывает окно листа, ловит курсор"
    "// (xPos, yPos -> mx, my) и перерисовывает фигуры, когда меняются размеры."
    "FLOAT init, sig, sigOld, i, ret"
    "STRING winName"
    "HANDLE hs, hBody, hCab, hT1, hH1, hT2, hH2"
    "FLOAT msg, xPos, yPos, fwKeys"
    "FLOAT mx, my"
    "FLOAT bodyX, bodyY, bodyW, bodyH"
    "FLOAT cabX, cabY, cabWb, cabWt, cabH"
    "FLOAT w1x, w1y, w1r, w2x, w2y, w2r, hubK"
    "COLORREF lampColor, lampBg"
    ""
    "if (init == 0)"
    "  // ползунки: где стоят в окне (OrgX, OrgY - шкала; nvX, nvY - число справа) и какой у них диапазон (lo..hi)" ]
    @ setVarLines @ [
    sprintf "  hs := OpenSchemeWindow(winName, \"CarDemo\", \"\")"
    sprintf "  ret := SetClientSize(winName, %d, %d)" lampWinW lampWinH
    "  hBody := GetObject2dByName(~hs, #0, \"car_body\")"
    "  hCab := GetObject2dByName(~hs, #0, \"car_cabin\")"
    "  hT1 := GetObject2dByName(~hs, #0, \"car_tire1\")"
    "  hH1 := GetObject2dByName(~hs, #0, \"car_hub1\")"
    "  hT2 := GetObject2dByName(~hs, #0, \"car_tire2\")"
    "  hH2 := GetObject2dByName(~hs, #0, \"car_hub2\")"
    "  RegisterObject(~hs, #0, \"\", WM_MOUSEMOVE, 0)"
    "  sigOld := -1"
    "  init := 1"
    "endif"
    ""
    "// курсор приходит в xPos, yPos при каждом движении мыши"
    "mx := xPos"
    "my := yPos"
    ""
    "// перерисовка фигур только когда размеры изменились (их считает блок CarGeometry)"
    "sig := bodyX + 3*bodyY + 5*bodyW + 7*bodyH + 11*cabX + 13*cabY + 17*cabWb + 19*cabWt + 23*cabH + 29*w1x + 31*w1y + 37*w1r + 41*w2x + 43*w2y + 47*w2r + 53*hubK"
    "if (init == 1 && ~sig != sigOld)"
    "  ret := SetVectorPoint2d(hs, hBody, 0, bodyX, bodyY)"
    "  ret := SetVectorPoint2d(hs, hBody, 1, bodyX + bodyW, bodyY)"
    "  ret := SetVectorPoint2d(hs, hBody, 2, bodyX + bodyW, bodyY + bodyH)"
    "  ret := SetVectorPoint2d(hs, hBody, 3, bodyX, bodyY + bodyH)"
    "  ret := SetVectorPoint2d(hs, hBody, 4, bodyX, bodyY)"
    "  ret := SetVectorPoint2d(hs, hCab, 0, cabX - cabWb/2, cabY)"
    "  ret := SetVectorPoint2d(hs, hCab, 1, cabX - cabWt/2, cabY - cabH)"
    "  ret := SetVectorPoint2d(hs, hCab, 2, cabX + cabWt/2, cabY - cabH)"
    "  ret := SetVectorPoint2d(hs, hCab, 3, cabX + cabWb/2, cabY)"
    "  ret := SetVectorPoint2d(hs, hCab, 4, cabX - cabWb/2, cabY)"
    "  // колёса параметрически: x = cx + r*cos(t), y = cy + r*sin(t), t = 2*pi*i/32"
    "  i := 0"
    "  while (~i <= 32)"
    "    ret := SetVectorPoint2d(hs, hT1, ~i, w1x + w1r*cos(~i*0.19634954), w1y + w1r*sin(~i*0.19634954))"
    "    ret := SetVectorPoint2d(hs, hH1, ~i, w1x + w1r*hubK*cos(~i*0.19634954), w1y + w1r*hubK*sin(~i*0.19634954))"
    "    ret := SetVectorPoint2d(hs, hT2, ~i, w2x + w2r*cos(~i*0.19634954), w2y + w2r*sin(~i*0.19634954))"
    "    ret := SetVectorPoint2d(hs, hH2, ~i, w2x + w2r*hubK*cos(~i*0.19634954), w2y + w2r*hubK*sin(~i*0.19634954))"
    "    i := ~i + 1"
    "  endwhile"
    "  sigOld := ~sig"
    "endif" ])

let v n d descr = jobj [ "name", jstr n; "default", jstr d; "description", jstr descr ]
let testVars =
    match Environment.GetEnvironmentVariable "XPOS" with
    | null | "" -> []
    | xs -> [ v "xPos" xs "тест: курсор X"; v "yPos" (Environment.GetEnvironmentVariable "YPOS") "тест: курсор Y" ]
let rootVars =
    testVars @
    [ v "winName" "CarWin" "Имя окна листа (в него встраивается лампа и рисуются ползунки)"
      v "bodyX" (f bodyX) "Кузов: левый край X (считает CarGeometry)"; v "bodyY" (f bodyY) "Кузов: верхний край Y"
      v "bodyW" (f bodyW) "Кузов: ширина"; v "bodyH" (f bodyH) "Кузов: высота"
      v "cabX" (f cabX) "Кабина: центр X"; v "cabY" (f cabY) "Кабина: нижний край Y"
      v "cabWb" (f cabWb) "Кабина: ширина снизу"; v "cabWt" (f cabWt) "Кабина: ширина сверху"; v "cabH" (f cabH) "Кабина: высота"
      v "w1x" (f w1x) "Колесо 1: центр X"; v "w1y" (f w1y) "Колесо 1: центр Y"; v "w1r" (f w1r) "Колесо 1: радиус"
      v "w2x" (f w2x) "Колесо 2: центр X"; v "w2y" (f w2y) "Колесо 2: центр Y"; v "w2r" (f w2r) "Колесо 2: радиус"
      v "hubK" (f hubK) "Ступица: радиус / радиус колеса"
      v "lampColor" "rgb(255,230,0)" "Лампа: цвет, когда горит"
      v "lampBg" "rgb(90,90,90)" "Лампа: цвет, когда погашена" ]

// ───────────── дети и связи корня ─────────────
let child id cls name x y = jobj [ "id", jstr id; "class", jstr cls; "name", jstr name; "x", jnum x; "y", jnum y ]
let pair a b = jarr [ jstr a; jstr b ]
let link (src: string) (dst: string) (pairs: (string * string) list) (pad: (float * float) option) =
    jobj [ yield "from", jstr src; yield "to", jstr dst
           match pad with Some (px, py) -> yield "pad", jarr [ jnum px; jnum py ] | None -> ()
           yield "vars", jarr [ for a, b in pairs -> pair a b ] ]

let slIds = [| "s1"; "s2"; "s3"; "s4"; "s5"; "s6" |]
let children =
    [ for i in 0 .. 5 do
        let (nm, _, _, _, _, _, _) = sliders.[i]
        yield child slIds.[i] "ParamSlider" nm (slX i) slY
      yield child "geo" "CarGeometry" "Расчёт" geoX geoY
      yield child "body" "CarRect" "Кузов" (partX 0) partY
      yield child "cab" "CarTrap" "Кабина" (partX 1) partY
      yield child "w1" "CarWheel" "Колесо1" (partX 2) partY
      yield child "w2" "CarWheel" "Колесо2" (partX 3) partY
      yield child "or" "OrBlock" "ИЛИ" orX orY
      yield child "lamp" "Lamp" "Лампа" lampX lampY ]
let geoPairs =
    [ "bodyX","bodyX"; "bodyY","bodyY"; "bodyW","bodyW"; "bodyH","bodyH"
      "cabX","cabX"; "cabY","cabY"; "cabWb","cabWb"; "cabWt","cabWt"; "cabH","cabH"
      "w1x","w1x"; "w1y","w1y"; "w1r","w1r"; "w2x","w2x"; "w2y","w2y"; "w2r","w2r" ]
let links =
    [ for i in 0 .. 5 do
        let (_, _, kv, _, _, _, _) = sliders.[i]
        yield link slIds.[i] "geo" [ "Value", kv ] None
      yield link "geo" "@" geoPairs (Some (geoX + 140.0, geoY))
      yield link "geo" "body" [ "bodyX","x0"; "bodyY","y0"; "bodyW","w"; "bodyH","h" ] None
      yield link "geo" "cab" [ "cabX","cx"; "cabY","yb"; "cabWb","wb"; "cabWt","wt"; "cabH","h" ] None
      yield link "geo" "w1" [ "w1x","cx"; "w1y","cy"; "w1r","r" ] None
      yield link "geo" "w2" [ "w2x","cx"; "w2y","cy"; "w2r","r" ] None
      for j, id in [ 0, "body"; 1, "cab"; 2, "w1"; 3, "w2" ] do
        yield link "@" id [ "mx","mx"; "my","my" ] (Some (partX j - 44.0, partY))
      yield link "body" "or" [ "inside","i1" ] None
      yield link "cab" "or" [ "inside","i2" ] None
      yield link "w1" "or" [ "inside","i3" ] None
      yield link "w2" "or" [ "inside","i4" ] None
      yield link "or" "lamp" [ "out","Light" ] None
      yield link "@" "lamp" [ "winName","WindowName"; "lampColor","Color"; "lampBg","BgColor" ] (Some (740.0, 620.0)) ]

let root =
    jobj [ "name", jstr "CarDemo"
           "description", jstr "Машинка из 2D-фигур на листе, лампа и ползунки размеров"
           "route", jstr "ortho"
           "text", jstr rootText
           "vars", jarr rootVars
           "children", jarr children
           "links", jarr links
           "labels", jarr labels
           "shapes", jarr shapes ]

// ───────────── вспомогательные классы ─────────────
let cls name descr (vars: JsonNode list) (text: string list) =
    jobj [ "name", jstr name; "description", jstr descr; "vars", jarr vars; "text", jstr (String.concat "\n" text) ]

let geometry =
    cls "CarGeometry" "Расчёт размеров: множители ползунков -> размеры деталей машинки"
        ([ v "kAll" (f kAll) "множитель: общий масштаб"; v "kBodyW" (f kBodyW) "множитель: длина кузова"; v "kBodyH" (f kBodyH) "множитель: высота кузова"
           v "kCab" (f kCab) "множитель: размер кабины"; v "kW1" (f kW1) "множитель: радиус колеса 1"; v "kW2" (f kW2) "множитель: радиус колеса 2"
           v "ax" (f ax) "база: центр машинки по X"; v "gy" (f gy) "база: линия земли (Y вниз)"
           v "baseBodyW" (f baseBodyW) "база: длина кузова"; v "baseBodyH" (f baseBodyH) "база: высота кузова"; v "baseClear" (f baseClear) "база: клиренс (кузов над землёй)"
           v "baseCabWb" (f baseCabWb) "база: кабина, ширина снизу"; v "baseCabWt" (f baseCabWt) "база: кабина, ширина сверху"; v "baseCabH" (f baseCabH) "база: кабина, высота"
           v "baseR" (f baseR) "база: радиус колеса"; v "w1off" (f w1off) "база: ось колеса 1 от левого края кузова"; v "w2off" (f w2off) "база: ось колеса 2 от левого края кузова" ])
        [ "// IN: множители kAll (общий), kBodyW, kBodyH, kCab, kW1, kW2 (от ползунков)."
          "// База (при масштабе 1): размеры ниже. OUT: размеры деталей для формул и рисунка."
          "FLOAT kAll, kBodyW, kBodyH, kCab, kW1, kW2"
          "FLOAT ax, gy, baseBodyW, baseBodyH, baseClear, baseCabWb, baseCabWt, baseCabH, baseR, w1off, w2off"
          "FLOAT bodyX, bodyY, bodyW, bodyH, cabX, cabY, cabWb, cabWt, cabH, w1x, w1y, w1r, w2x, w2y, w2r"
          ""
          "// кузов: по центру ax, стоит на клиренсе над землёй gy"
          "bodyW := kAll * kBodyW * baseBodyW"
          "bodyH := kAll * kBodyH * baseBodyH"
          "bodyX := ax - ~bodyW / 2"
          "bodyY := gy - kAll * baseClear - ~bodyH"
          "// кабина: стоит на кузове, размер = общий масштаб * множитель кабины"
          "cabWb := kAll * kCab * baseCabWb"
          "cabWt := kAll * kCab * baseCabWt"
          "cabH := kAll * kCab * baseCabH"
          "cabX := ax"
          "cabY := ~bodyY"
          "// колёса: радиус = масштаб * множитель; стоят на земле (y = gy - r); оси - по длине кузова"
          "w1r := kAll * kW1 * baseR"
          "w2r := kAll * kW2 * baseR"
          "w1x := ~bodyX + w1off * ~bodyW / baseBodyW"
          "w2x := ~bodyX + w2off * ~bodyW / baseBodyW"
          "w1y := gy - ~w1r"
          "w2y := gy - ~w2r" ]

let rect =
    cls "CarRect" "Блок-формула: прямоугольник. inside = 1, если курсор внутри или на границе"
        [ v "x0" (f bodyX) "левый край"; v "y0" (f bodyY) "верхний край"; v "w" (f bodyW) "ширина"; v "h" (f bodyH) "высота" ]
        [ "// IN: x0,y0,w,h и курсор mx,my.  OUT: inside (1 - курсор в прямоугольнике или на границе)"
          "FLOAT x0, y0, w, h"
          "FLOAT mx, my"
          "FLOAT inside"
          "// le(a) = 1 - ed(a): 1 при a <= 0 (ed(a) = 1 только при a > 0)"
          "inside := (1 - ed(abs(mx - x0 - w/2) - w/2)) * (1 - ed(abs(my - y0 - h/2) - h/2))" ]
let trap =
    cls "CarTrap" "Блок-формула: симметричная трапеция"
        [ v "cx" (f cabX) "центр X"; v "yb" (f cabY) "нижний край Y"; v "wb" (f cabWb) "ширина снизу"; v "wt" (f cabWt) "ширина сверху"; v "h" (f cabH) "высота" ]
        [ "// IN: cx,yb,wb,wt,h и курсор mx,my.  OUT: inside"
          "FLOAT cx, yb, wb, wt, h"
          "FLOAT mx, my"
          "FLOAT inside"
          "// hw - полуширина трапеции на высоте my: hw = (wt + (wb-wt)*(my-yb+h)/h)/2"
          "inside := (1 - ed(yb - h - my)) * (1 - ed(my - yb)) * (1 - ed(abs(mx - cx) - (wt + (wb - wt) * (my - yb + h) / h) / 2))" ]
let wheel =
    cls "CarWheel" "Блок-формула: круг (колесо)"
        [ v "cx" (f w1x) "центр X"; v "cy" (f w1y) "центр Y"; v "r" (f w1r) "радиус" ]
        [ "// IN: cx,cy,r и курсор mx,my.  OUT: inside (1 - внутри круга или на окружности)"
          "FLOAT cx, cy, r"
          "FLOAT mx, my"
          "FLOAT inside"
          "inside := 1 - ed((mx - cx)*(mx - cx) + (my - cy)*(my - cy) - r*r)" ]
let orb =
    cls "OrBlock" "Блок ИЛИ: out = 1, если хотя бы один вход > 0 (объединение деталей)"
        [ v "i1" "0" "вход 1"; v "i2" "0" "вход 2"; v "i3" "0" "вход 3"; v "i4" "0" "вход 4" ]
        [ "// IN: i1..i4 (0 или 1).  OUT: out = 1, если курсор попал хотя бы в одну деталь"
          "FLOAT i1, i2, i3, i4"
          "FLOAT out"
          "out := ed(i1 + i2 + i3 + i4)" ]

// ParamSlider = библиотечный ползунок HSlider + число NumberView (индикатор значения)
let paramSlider =
    jobj [ "name", jstr "ParamSlider"
           "description", jstr "Ползунок (шкала с палочкой) с индикатором числа. Value - множитель размера в диапазоне lo..hi"
           "text", jstr (String.concat "\n" [
               "// Обёртка над библиотечными HSlider (шкала с палочкой) и NumberView (число справа)."
               "// Value - выбранное значение (множитель). lo..hi - диапазон, Width - длина шкалы."
               "// OrgX, OrgY - положение шкалы в окне WindowName; nvX, nvY - положение числа (задаёт CarDemo)."
               "STRING WindowName"
               "FLOAT Value, lo, hi, Width, OrgX, OrgY, nvX, nvY, nvSize" ])
           "vars", jarr [ v "WindowName" "CarWin" "имя окна, в котором рисуется ползунок"; v "Value" "" "значение (множитель)"
                          v "lo" "0.6" "минимум"; v "hi" "1.4" "максимум"; v "Width" (f sliderW) "длина шкалы, пикселей"
                          v "nvSize" "2" "знаков после запятой у числа" ]
           "children", jarr [ child "sl" "HSlider" "Шкала" 150.0 70.0; child "nv" "NumberView" "Число" 300.0 70.0 ]
           "links", jarr [ link "@" "sl" [ "Value","Value"; "lo","min"; "hi","max"; "Width","Width"; "OrgX","OrgX"; "OrgY","OrgY"; "WindowName","WindowName" ] (Some (30.0, 70.0))
                           link "@" "nv" [ "Value","Value"; "nvX","OrgX"; "nvY","OrgY"; "nvSize","size"; "WindowName","WindowName" ] (Some (30.0, 130.0)) ]
           "labels", jarr [ label "ParamSlider: ползунок (HSlider) + число (NumberView)" 20 10 12 true blue
                            label "Value - множитель размера (от lo до hi). Шкалу и число рисуют библиотечные имиджи\nв окне WindowName в точках OrgX,OrgY и nvX,nvY." 20 32 9 false grey
                            label "шкала с палочкой" 130 110 9 false grey; label "число" 290 110 9 false grey ] ]

let spec = jobj [ "root", jstr "CarDemo"; "classes", jarr [ root; geometry; rect; trap; wheel; orb; paramSlider ] ]
File.WriteAllText("spec.json", spec.ToJsonString(Text.Json.JsonSerializerOptions(WriteIndented = true, Encoder = Text.Encodings.Web.JavaScriptEncoder.UnsafeRelaxedJsonEscaping)))
printfn "spec.json written"
