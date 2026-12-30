import Compression

namespace Path103
open Finset

/-- On K₂ take the only edge twice. Treating a heavy block as a singleton
or using its image prematurely changes exactly the singleton statistic. -/
theorem repeated_edge :
    let inc := fun _ : Fin 1 ↦ (univ : Finset (Fin 2))
    let f := fun _ : Fin 2 ↦ (0 : Fin 1)
    let g := fun _ : Fin 1 ↦ (0 : Fin 1)
    namedProfile inc f = (2,0) ∧
    blockProfile inc (fun _ : Fin 1 ↦ 2) g = (2,0) ∧
    blockProfile inc (fun _ : Fin 1 ↦ 1) g = (2,2) ∧
    setProfile inc (univ.image f) = (2,2) := by
  decide

end Path103

#print axioms Path103.repeated_edge
