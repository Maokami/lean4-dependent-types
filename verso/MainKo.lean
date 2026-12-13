import DTBook.Korean

open Verso Verso.Genre Verso.Genre.Manual
open Verso.Output.Html

-- The published site renders the Korean chapters through build_site.py. This entry point
-- renders the complete Korean edition on its own, for proofreading all translations together.
def main := manualMain (%doc DTBook.Korean) (config := {
  htmlDepth := 1
  emitHtmlMulti := .immediately
  extraFiles := [("static", "static")]
  extraHead := #[
    {{<link rel="stylesheet" href="static/reader.css"/>}},
    {{<link rel="stylesheet" href="static/textbook-ui.css"/>}},
    {{<script defer="defer" src="static/reader.js"></script>}}]
})
