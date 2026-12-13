import DTBook

open Verso Verso.Genre Verso.Genre.Manual
open Verso.Output.Html

def main := manualMain (%doc DTBook) (config := {
  htmlDepth := 1
  emitHtmlMulti := .immediately
  extraFiles := [("static", "static")]
  extraHead := #[
    {{<link rel="stylesheet" href="static/reader.css"/>}},
    {{<link rel="stylesheet" href="static/textbook-ui.css"/>}},
    {{<script defer="defer" src="static/reader.js"></script>}}]
})
