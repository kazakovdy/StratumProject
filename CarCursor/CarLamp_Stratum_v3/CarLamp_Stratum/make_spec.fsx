open System
open System.Text.Json.Nodes
open System.IO

let rgb r g b = int64 ((b <<< 16) ||| (g <<< 8) ||| r)
let jstr (s: string) = JsonValue.Create s :> JsonNode
let jnum (x: float) = JsonValue.Create x :> JsonNode
let jobj kv = let o = JsonObject() in (for (k: string), (v: JsonNode) in kv do o.[k] <- v); o :> JsonNode
let jarr (xs: JsonNode list) = let a = JsonArray() in (for x in xs do a.Add x); a :> JsonNode
let pts (ps: (float * float) list) = jarr [ for x, y in ps -> jarr [ jnum x; jnum y ] ]

// ── default car geometry (sheet coordinates, y down) ──
let bodyX, bodyY, bodyW, bodyH = 60.0, 170.0, 330.0, 60.0
let cabX, cabY, cabWb, cabWt, cabH = 225.0, 170.0, 180.0, 120.0, 55.0
let w1x, w1y, w1r = 130.0, 230.0, 32.0
let w2x, w2y, w2r = 320.0, 230.0, 32.0
let hubK = 0.4
let lampX, lampY = 600.0, 100.0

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

let label (text: string) (x: float) (y: float) (size: int) (bold: bool) (color: int) =
    jobj [ "text", jstr text; "x", jnum x; "y", jnum y; "size", jnum (float size); "bold", JsonValue.Create(bold) :> JsonNode; "color", jnum (float color) ]
let grey = 0x606060
let blue = 0x802000    // dark blue in BBGGRR

let rows = [| 395.0; 465.0; 535.0; 605.0 |]
let labels =
    [ label "Машинка и лампа: лампа горит, если курсор внутри машинки или на её границе" 20 6 14 true 0
      label "Двигайте курсор над окном. Рисунок - фигуры на этом листе, формулы считают блоки схемы ниже." 20 28 10 false grey
      label "Лампа (из библиотеки Стратума):\nсерая - курсор вне машинки,\nжёлтая - внутри или на границе" 410 58 9 false blue
      label "Light = out\n(> 0 - горит)" 602 330 9 false grey
      label "имя окна и\nцвета лампы" 650 433 9 false grey
      label "СХЕМА: параметры (слева)  ->  блоки-формулы  ->  ИЛИ  ->  лампа" 20 300 12 true blue
      label "ed(x) = 1 только при x > 0, поэтому «внутри или на границе» = 1 - ed(f), где f <= 0 внутри детали." 20 322 10 false grey
      label "Параметры (переменные CarDemo)" 20 350 10 true blue
      label "Блоки (классы-формулы)" 300 350 10 true blue
      label "КУЗОВ (прямоугольник):\n|mx-xc| <= w/2  и  |my-yc| <= h/2" 80 (rows.[0] - 20.0) 9 false 0
      label "bodyX bodyY bodyW bodyH  +  курсор mx my" 80 (rows.[0] + 20.0) 9 false grey
      label "КАБИНА (трапеция):\nyb-h <= my <= yb  и  |mx-cx| <= hw(my)\nhw = (wt + (wb-wt)*(my-yb+h)/h) / 2" 80 (rows.[1] - 20.0) 9 false 0
      label "cabX cabY cabWb cabWt cabH  +  курсор mx my" 80 (rows.[1] + 20.0) 9 false grey
      label "КОЛЕСО 1 (круг):\n(mx-cx)^2 + (my-cy)^2 <= r^2" 80 (rows.[2] - 20.0) 9 false 0
      label "w1x w1y w1r  +  курсор mx my" 80 (rows.[2] + 20.0) 9 false grey
      label "КОЛЕСО 2 (круг):\n(mx-cx)^2 + (my-cy)^2 <= r^2" 80 (rows.[3] - 20.0) 9 false 0
      label "w2x w2y w2r  +  курсор mx my" 80 (rows.[3] + 20.0) 9 false grey
      label "ИЛИ:  out =\ned(in1 + in2 + in3 + in4)" 545 550 9 false 0 ]

let rootText = String.concat "\n" [
    "// ===== Машинка и лампа, реагирующая на курсор ====="
    "// Фигуры машинки нарисованы прямо на этом листе: car_body, car_cabin, car_tire1/2, car_hub1/2."
    "// Блоки схемы по формулам проверяют, попал ли курсор в деталь; блок ИЛИ зажигает лампу."
    "// Этот текст: открывает окно листа, ловит курсор (xPos,yPos -> mx,my) и перерисовывает"
    "// фигуры, когда меняются параметры деталей (переменные ниже)."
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
    "  hs := OpenSchemeWindow(winName, \"CarDemo\", \"\")"
    "  ret := SetClientSize(winName, 720, 290)"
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
    "// перерисовка фигур только когда параметры изменились"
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
    "endif" ]

let v n d descr = jobj [ "name", jstr n; "default", jstr d; "description", jstr descr ]
let f (x: float) = string x
let testVars = match Environment.GetEnvironmentVariable "XPOS" with null | "" -> [] | xs -> [ jobj [ "name", jstr "xPos"; "default", jstr xs ]; jobj [ "name", jstr "yPos"; "default", jstr (Environment.GetEnvironmentVariable "YPOS") ] ]
let rootVars =
  testVars @
    [ v "winName" "CarWin" "Имя окна листа (в него встраивается библиотечная лампа)"
      v "bodyX" (f bodyX) "Кузов: левый край X"; v "bodyY" (f bodyY) "Кузов: верхний край Y"
      v "bodyW" (f bodyW) "Кузов: ширина"; v "bodyH" (f bodyH) "Кузов: высота"
      v "cabX" (f cabX) "Кабина: центр X"; v "cabY" (f cabY) "Кабина: нижний край Y"
      v "cabWb" (f cabWb) "Кабина: ширина снизу"; v "cabWt" (f cabWt) "Кабина: ширина сверху"; v "cabH" (f cabH) "Кабина: высота"
      v "w1x" (f w1x) "Колесо 1: центр X"; v "w1y" (f w1y) "Колесо 1: центр Y"; v "w1r" (f w1r) "Колесо 1: радиус"
      v "w2x" (f w2x) "Колесо 2: центр X"; v "w2y" (f w2y) "Колесо 2: центр Y"; v "w2r" (f w2r) "Колесо 2: радиус"
      v "hubK" (f hubK) "Ступица: радиус / радиус колеса"
      v "lampColor" "rgb(255,230,0)" "Лампа: цвет, когда горит"
      v "lampBg" "rgb(90,90,90)" "Лампа: цвет, когда погашена" ]

let child id cls name x y = jobj [ "id", jstr id; "class", jstr cls; "name", jstr name; "x", jnum x; "y", jnum y ]
let pair a b = jarr [ jstr a; jstr b ]
let link (src: string) (dst: string) (pairs: (string * string) list) (pad: (float * float) option) =
    jobj [ yield "from", jstr src; yield "to", jstr dst
           match pad with Some (px, py) -> yield "pad", jarr [ jnum px; jnum py ] | None -> ()
           yield "vars", jarr [ for a, b in pairs -> pair a b ] ]

let lampVar = "Light"   // входная переменная библиотечной Lamp (>0 - горит)
let children =
    [ child "body" "CarRect" "Кузов" 330.0 rows.[0]
      child "cab" "CarTrap" "Кабина" 330.0 rows.[1]
      child "w1" "CarWheel" "Колесо1" 330.0 rows.[2]
      child "w2" "CarWheel" "Колесо2" 330.0 rows.[3]
      child "or" "OrBlock" "ИЛИ" 560.0 500.0
      child "lamp" "Lamp" "Лампа" lampX lampY ]
let links =
    [ link "@" "body" [ "bodyX","x0"; "bodyY","y0"; "bodyW","w"; "bodyH","h"; "mx","mx"; "my","my" ] (Some (40.0, rows.[0]))
      link "@" "cab" [ "cabX","cx"; "cabY","yb"; "cabWb","wb"; "cabWt","wt"; "cabH","h"; "mx","mx"; "my","my" ] (Some (40.0, rows.[1]))
      link "@" "w1" [ "w1x","cx"; "w1y","cy"; "w1r","r"; "mx","mx"; "my","my" ] (Some (40.0, rows.[2]))
      link "@" "w2" [ "w2x","cx"; "w2y","cy"; "w2r","r"; "mx","mx"; "my","my" ] (Some (40.0, rows.[3]))
      link "body" "or" [ "inside","i1" ] None
      link "cab" "or" [ "inside","i2" ] None
      link "w1" "or" [ "inside","i3" ] None
      link "w2" "or" [ "inside","i4" ] None
      link "or" "lamp" [ "out", lampVar ] None
      link "@" "lamp" [ "winName","WindowName"; "lampColor","Color"; "lampBg","BgColor" ] (Some (690.0, 395.0)) ]

let root =
    jobj [ "name", jstr "CarDemo"
           "description", jstr "Машинка из 2D-фигур на листе и лампа, реагирующая на курсор"
           "text", jstr rootText
           "vars", jarr rootVars
           "children", jarr children
           "links", jarr links
           "labels", jarr labels
           "shapes", jarr shapes ]

let cls name descr (vars: JsonNode list) (text: string list) =
    jobj [ "name", jstr name; "description", jstr descr; "vars", jarr vars; "text", jstr (String.concat "\n" text) ]

let rect =
    cls "CarRect" "Блок-формула: прямоугольник. inside = 1, если курсор внутри или на границе" [ v "x0" "60" "левый край"; v "y0" "170" "верхний край"; v "w" "330" "ширина"; v "h" "60" "высота" ] [
        "// IN: параметры x0,y0,w,h и курсор mx,my.  OUT: inside (1 - курсор в прямоугольнике или на границе)"
        "FLOAT x0, y0, w, h"
        "FLOAT mx, my"
        "FLOAT inside"
        "// le(a) = 1 - ed(a): 1 при a <= 0 (ed(a) = 1 только при a > 0)"
        "inside := (1 - ed(abs(mx - x0 - w/2) - w/2)) * (1 - ed(abs(my - y0 - h/2) - h/2))" ]
let trap =
    cls "CarTrap" "Блок-формула: симметричная трапеция" [ v "cx" "225" "центр X"; v "yb" "170" "нижний край Y"; v "wb" "180" "ширина снизу"; v "wt" "120" "ширина сверху"; v "h" "55" "высота" ] [
        "// IN: cx,yb,wb,wt,h и курсор mx,my.  OUT: inside"
        "FLOAT cx, yb, wb, wt, h"
        "FLOAT mx, my"
        "FLOAT inside"
        "// hw - полуширина трапеции на высоте my: hw = (wt + (wb-wt)*(my-yb+h)/h)/2"
        "inside := (1 - ed(yb - h - my)) * (1 - ed(my - yb)) * (1 - ed(abs(mx - cx) - (wt + (wb - wt) * (my - yb + h) / h) / 2))" ]
let wheel =
    cls "CarWheel" "Блок-формула: круг (колесо)" [ v "cx" "130" "центр X"; v "cy" "230" "центр Y"; v "r" "32" "радиус" ] [
        "// IN: cx,cy,r и курсор mx,my.  OUT: inside (1 - внутри круга или на окружности)"
        "FLOAT cx, cy, r"
        "FLOAT mx, my"
        "FLOAT inside"
        "inside := 1 - ed((mx - cx)*(mx - cx) + (my - cy)*(my - cy) - r*r)" ]
let orb =
    cls "OrBlock" "Блок ИЛИ: out = 1, если хотя бы один вход > 0 (объединение деталей)" [ v "i1" "0" "вход 1"; v "i2" "0" "вход 2"; v "i3" "0" "вход 3"; v "i4" "0" "вход 4" ] [
        "// IN: i1..i4 (0 или 1).  OUT: out = 1, если курсор попал хотя бы в одну деталь"
        "FLOAT i1, i2, i3, i4"
        "FLOAT out"
        "out := ed(i1 + i2 + i3 + i4)" ]

let spec = jobj [ "root", jstr "CarDemo"; "classes", jarr [ root; rect; trap; wheel; orb ] ]
File.WriteAllText("spec.json", spec.ToJsonString(Text.Json.JsonSerializerOptions(WriteIndented = true, Encoder = Text.Encodings.Web.JavaScriptEncoder.UnsafeRelaxedJsonEscaping)))
printfn "spec.json written"
