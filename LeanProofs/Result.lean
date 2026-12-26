import LeanProofs.Checker
open C4

def zipText : String := include_str "best_zip.txt"

theorem result : Win g76 ⟨0, 0⟩ :=
  verify_sound (s := zipText) (by native_decide)

#print axioms result
