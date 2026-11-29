import TetrahedralPlusOneSquare.NormEleven.DyadicSimple
import TetrahedralPlusOneSquare.NormEleven.ParityDirectionData

namespace TetrahedralPlusOneSquare.NormEleven

namespace Dyadic1
open Quartic1 R
theorem roots (m : ℤ) (hm : f (xi0*(↑(rhoU^m):R))=0) : m=0 ∨ m= -1 :=
  DyadicSimple.pair f rhoU xi0 Differential1.unique m hm
end Dyadic1

namespace Dyadic3
open Quartic3 R
theorem roots (m : ℤ) (hm : f (xi0*(↑(rhoU^m):R))=0) : m=0 ∨ m= -1 :=
  DyadicSimple.pair f rhoU xi0 Differential3.unique m hm
end Dyadic3

end TetrahedralPlusOneSquare.NormEleven
