namespace DTBook.Diagrams

def escapeXml (text : String) : String :=
  text.foldl (init := "") fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | '"' => acc ++ "&quot;"
    | _ => acc.push c

def styleSheet : String := "
  @font-face {
    font-family: \"DT Diagram Sans\";
    src: url(\"static/fonts/PretendardVariable.woff2\") format(\"woff2\");
    font-weight: 400 700;
    font-display: swap;
  }
  @font-face {
    font-family: \"DT Diagram Mono\";
    src: url(\"static/fonts/JuliaMono-Regular.woff2\") format(\"woff2\");
    font-weight: 400;
    font-display: swap;
  }
  @font-face {
    font-family: \"DT Diagram Mono\";
    src: url(\"static/fonts/JuliaMono-Bold.woff2\") format(\"woff2\");
    font-weight: 700;
    font-display: swap;
  }
  .dv2 {
    --dv2-bg: #fbfdfc;
    --dv2-surface: #ffffff;
    --dv2-soft: #f2f7f5;
    --dv2-ink: #1d2a33;
    --dv2-muted: #4b5d6b;
    --dv2-border: #b6c6d0;
    --dv2-divider: #d4dfe5;
    --dv2-accent: #1d5046;
    --dv2-accent-fill: #e8f3f0;
    --dv2-blue: #234e86;
    --dv2-blue-fill: #ecf2fa;
    --dv2-amber: #8a4b08;
    --dv2-amber-fill: #fdf3e1;
    --dv2-rose: #932f45;
    --dv2-rose-fill: #fbecef;
    font: 500 13.5px/1.35 \"DT Diagram Sans\", \"Pretendard Variable\", \"Noto Sans KR\", system-ui, sans-serif;
    color: var(--dv2-ink);
  }
  html[data-textbook-dark] .dv2 {
    --dv2-bg: #172027;
    --dv2-surface: #222e38;
    --dv2-soft: #1b262f;
    --dv2-ink: #e6edf3;
    --dv2-muted: #b3c1cd;
    --dv2-border: #5f7483;
    --dv2-divider: #3f5260;
    --dv2-accent: #9be3cb;
    --dv2-accent-fill: #1b3833;
    --dv2-blue: #9ec5fe;
    --dv2-blue-fill: #1d3047;
    --dv2-amber: #f6c978;
    --dv2-amber-fill: #3b2e19;
    --dv2-rose: #f7a8b8;
    --dv2-rose-fill: #3f212b;
  }
  .dv2 .panel { fill: var(--dv2-bg); stroke: var(--dv2-divider); stroke-width: 1.25; }
  .dv2 .panel-alt { fill: var(--dv2-surface); }
  .dv2 .box { fill: var(--dv2-surface); stroke: var(--dv2-border); stroke-width: 1.4; }
  .dv2 .box-soft { fill: var(--dv2-soft); stroke: var(--dv2-border); stroke-width: 1.2; }
  .dv2 .box-positive { fill: var(--dv2-accent-fill); stroke: var(--dv2-accent); stroke-width: 1.6; }
  .dv2 .box-focus { fill: var(--dv2-blue-fill); stroke: var(--dv2-blue); stroke-width: 1.6; }
  .dv2 .box-caution { fill: var(--dv2-amber-fill); stroke: var(--dv2-amber); stroke-width: 1.6; }
  .dv2 .box-critical { fill: var(--dv2-rose-fill); stroke: var(--dv2-rose); stroke-width: 1.6; stroke-dasharray: 5 3; }
  .dv2 .pill { fill: var(--dv2-accent-fill); stroke: var(--dv2-accent); stroke-width: 1.2; }
  .dv2 .pill-focus { fill: var(--dv2-blue-fill); stroke: var(--dv2-blue); }
  .dv2 .pill-caution { fill: var(--dv2-amber-fill); stroke: var(--dv2-amber); }
  .dv2 .pill-critical { fill: var(--dv2-rose-fill); stroke: var(--dv2-rose); }
  .dv2 .edge { fill: none; stroke: var(--dv2-muted); stroke-width: 1.75; stroke-linecap: round; stroke-linejoin: round; }
  .dv2 .edge-accent { stroke: var(--dv2-accent); stroke-width: 2; }
  .dv2 .edge-focus { stroke: var(--dv2-blue); stroke-width: 2; }
  .dv2 .edge-caution { stroke: var(--dv2-amber); stroke-dasharray: 5 4; }
  .dv2 .edge-critical { stroke: var(--dv2-rose); stroke-dasharray: 4 3; }
  .dv2 .divider { stroke: var(--dv2-divider); stroke-width: 1.2; stroke-dasharray: 4 4; }
  .dv2 text { fill: var(--dv2-ink); }
  .dv2 .title { font-size: 14.5px; font-weight: 700; }
  .dv2 .badge { font-size: 11.5px; font-weight: 700; letter-spacing: .02em; }
  .dv2 .note { font-size: 12.2px; fill: var(--dv2-muted); }
  .dv2 .key { font-weight: 700; }
  .dv2 .good { fill: var(--dv2-accent); font-weight: 700; }
  .dv2 .focus { fill: var(--dv2-blue); font-weight: 700; }
  .dv2 .warn { fill: var(--dv2-amber); font-weight: 700; }
  .dv2 .bad { fill: var(--dv2-rose); font-weight: 700; }
  .dv2 .code, .dv2 .math {
    font-family: \"DT Diagram Mono\", \"JuliaMono\", ui-monospace, SFMono-Regular, Menlo, monospace;
    font-size: 12.8px;
  }
  .dv2 .math-var { font-style: italic; }
  .dv2-trace {
    margin-top: .75rem;
    padding: .65rem .75rem;
    border: 1px solid #c9d8d3;
    border-radius: .55rem;
    background: var(--fig-panel, #fff);
  }
  .dv2-trace fieldset { border: 0; margin: 0; padding: 0; min-width: 0; }
  .dv2-trace legend { font-weight: 700; font-size: .88rem; margin-bottom: .45rem; color: var(--fig-accent, #1d5046); }
  .dv2-trace input { position: absolute; opacity: 0; pointer-events: none; }
  .dv2-trace-tabs { display: flex; flex-wrap: wrap; gap: .35rem; margin-bottom: .55rem; }
  .dv2-trace label {
    padding: .3rem .62rem;
    min-height: 2rem;
    display: inline-flex;
    align-items: center;
    border: 1px solid var(--fig-border, #b6c6d0);
    border-radius: 999px;
    font-size: .84rem;
    font-weight: 600;
    cursor: pointer;
  }
  .dv2-trace-step {
    display: none;
    padding: .55rem .7rem;
    border-radius: .45rem;
    background: var(--fig-surface, #f5f8fa);
    font: .88rem/1.5 \"DT Diagram Mono\", \"JuliaMono\", ui-monospace, monospace;
    overflow-x: auto;
  }
  @media print {
    .dv2 {
      --dv2-bg: #ffffff !important;
      --dv2-surface: #ffffff !important;
      --dv2-soft: #f6f8f9 !important;
      --dv2-ink: #111827 !important;
      --dv2-muted: #374151 !important;
      --dv2-border: #4b5563 !important;
      --dv2-divider: #9ca3af !important;
      --dv2-accent: #0f3d35 !important;
      --dv2-accent-fill: #eef5f3 !important;
      --dv2-blue: #1d3f72 !important;
      --dv2-blue-fill: #eff4fb !important;
      --dv2-amber: #783f04 !important;
      --dv2-amber-fill: #fbf5ea !important;
      --dv2-rose: #7f1d32 !important;
      --dv2-rose-fill: #faf0f2 !important;
    }
    .dv2-trace-tabs { display: none; }
    .dv2-trace-step { display: block !important; margin-top: .35rem; background: #fff; border: .6pt solid #9ca3af; }
  }
  @media (forced-colors: active) {
    .dv2 :is(.panel, .box, .box-soft, .box-positive, .box-focus, .box-caution, .box-critical, .pill) {
      fill: Canvas !important;
      stroke: CanvasText !important;
    }
    .dv2 :is(.edge, .divider) { stroke: CanvasText !important; }
    .dv2 text { fill: CanvasText !important; }
  }
"

def arrowDefs (scope : String) : String :=
  s!"<defs><marker id=\"{scope}-arrow\" viewBox=\"0 0 10 8\" refX=\"8.5\" refY=\"4\" markerWidth=\"7\" markerHeight=\"5.8\" orient=\"auto-start-reverse\"><path d=\"M1 1 L8.5 4 L1 7 Z\" fill=\"context-stroke\"/></marker></defs>"

def diagram (id : String) (height : Nat) (title desc body : String) (width : Nat := 680) : String :=
  s!"<svg class=\"dv2\" xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {width} {height}\" role=\"img\" aria-labelledby=\"{id}-title {id}-desc\">" ++
    s!"<title id=\"{id}-title\">{escapeXml title}</title>" ++
    s!"<desc id=\"{id}-desc\">{escapeXml desc}</desc>" ++
    s!"<style>{styleSheet}</style>" ++
    arrowDefs id ++
    body ++
    "</svg>"

def codeSpan (value : String) (cls := "code") : String :=
  s!"<tspan class=\"{cls}\">{escapeXml value}</tspan>"

def mathVar (value : String) : String :=
  s!"<tspan class=\"math math-var\">{escapeXml value}</tspan>"

def formula (value : String) : String :=
  s!"<tspan class=\"math\">{escapeXml value}</tspan>"

def labelAt (x y : Nat) (content : String) (cls := "label") (anchor := "middle") : String :=
  s!"<text x=\"{x}\" y=\"{y}\" text-anchor=\"{anchor}\" dominant-baseline=\"central\" class=\"{cls}\">{content}</text>"

def textAt (x y : Nat) (value : String) (cls := "label") (anchor := "middle") : String :=
  labelAt x y (escapeXml value) cls anchor

def badgePill (x y width : Nat) (text : String) (tone := "") : String :=
  let pillCls := if tone.isEmpty then "pill" else s!"pill pill-{tone}"
  let textCls := match tone with
    | "focus" => "badge focus"
    | "caution" => "badge warn"
    | "critical" => "badge bad"
    | _ => "badge good"
  s!"<rect x=\"{x - width / 2}\" y=\"{y - 11}\" width=\"{width}\" height=\"22\" rx=\"11\" class=\"{pillCls}\"/>" ++
    textAt x y text textCls

def panelCard (x y width height : Nat) (step : Nat) (title : String) (alt := false) : String :=
  let cls := if alt then "panel panel-alt" else "panel"
  s!"<rect x=\"{x}\" y=\"{y}\" width=\"{width}\" height=\"{height}\" rx=\"12\" class=\"{cls}\"/>" ++
    badgePill (x + 24) (y + 22) 26 (toString step) ++
    textAt (x + 46) (y + 22) title "title" "start"

def stateBox (x y width height : Nat) (tone := "") : String :=
  let cls := if tone.isEmpty then "box" else s!"box box-{tone}"
  s!"<rect x=\"{x - width / 2}\" y=\"{y - height / 2}\" width=\"{width}\" height=\"{height}\" rx=\"8\" class=\"{cls}\"/>"

def edge (path : String) (cls := "edge") (arrowScope := "") : String :=
  let marker := if arrowScope.isEmpty then "" else s!" marker-end=\"url(#{arrowScope}-arrow)\""
  s!"<path d=\"{path}\" class=\"{cls}\"{marker}/>"

def labeledArrow (scope : String) (x1 x2 y : Nat) (labelY : Nat) (label : String) (tone := "accent") : String :=
  let textCls := match tone with
    | "focus" => "code focus"
    | "caution" => "code warn"
    | "critical" => "code bad"
    | _ => "code good"
  edge s!"M{x1} {y} L{x2} {y}" s!"edge edge-{tone}" scope ++
    labelAt ((x1 + x2) / 2) labelY label textCls

def curvedArrow (scope : String) (path : String) (tone := "accent") : String :=
  edge path s!"edge edge-{tone}" scope

def opNode (x y : Nat) (op : String) (tone := "positive") : String :=
  stateBox x y 62 30 tone ++ textAt x y op "code key"

def leafNode (x y : Nat) (value : String) (width := 58) (tone := "") : String :=
  stateBox x y width 28 tone ++ textAt x y value "code"

def stateChip (x y width : Nat) (env : String) (tone := "soft") : String :=
  stateBox x y width 28 tone ++ textAt x y env "code"

def verdict (x y width : Nat) (ok : Bool) (text : String) (mono := true) : String :=
  let tone := if ok then "positive" else "critical"
  let mark := if ok then "✓ " else "✗ "
  let cls := (if mono then "code " else "") ++ (if ok then "good" else "bad")
  stateBox x y width 30 tone ++ textAt x y (mark ++ text) cls

def traceChoices (name legend : String) (steps : List (String × String)) : String :=
  let rules := steps.zipIdx.foldl (init := "") fun acc (_, idx) =>
    let id := s!"{name}-{idx}"
    acc ++
      s!".dv2-trace:has(#{id}:checked) label[for=\"{id}\"] \{ background: var(--fig-accent, #1d5046); color: var(--fig-panel, #fff); border-color: transparent; }" ++
      s!".dv2-trace:has(#{id}:checked) .{id} \{ display: block; }"
  let inputs := steps.zipIdx.foldl (init := "") fun acc (_, idx) =>
    let checked := if idx == 0 then " checked" else ""
    acc ++ s!"<input type=\"radio\" name=\"{name}\" id=\"{name}-{idx}\"{checked}/>"
  let tabs := steps.zipIdx.foldl (init := "") fun acc ((tab, _), idx) =>
    acc ++ s!"<label for=\"{name}-{idx}\">{escapeXml tab}</label>"
  let bodies := steps.zipIdx.foldl (init := "") fun acc ((_, body), idx) =>
    acc ++ s!"<div class=\"dv2-trace-step {name}-{idx}\">{body}</div>"
  s!"<div class=\"dv2-trace\"><style>{rules}</style><fieldset><legend>{escapeXml legend}</legend>{inputs}<div class=\"dv2-trace-tabs\">{tabs}</div>{bodies}</fieldset></div>"

end DTBook.Diagrams
