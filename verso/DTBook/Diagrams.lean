import DTBook.Diagrams.Part1
import DTBook.Diagrams.Part2
import DTBook.Diagrams.Part3
import DTBook.Diagrams.Part4

namespace Verso.Genre.Manual

def renderDiagram (name : String) (ko : Bool) (scope : String := name) : Option String :=
  DTBook.Diagrams.renderPart1 name ko scope <|>
    DTBook.Diagrams.renderPart2 name ko scope <|>
    DTBook.Diagrams.renderPart3 name ko scope <|>
    DTBook.Diagrams.renderPart4 name ko scope

end Verso.Genre.Manual
