import LeanProofs.Spec
import Std.Data.HashSet
namespace C4

/-! # 証明済み局面の表 -/

/-- 「この局面は手番側の勝ち (isW) / 負け」という事実。 -/
structure Fact where
  cur  : Nat
  mask : Nat
  isW  : Bool
deriving DecidableEq

def Holds (g : Geo) : Fact → Prop
  | ⟨c, m, true⟩  => Win g ⟨c, m⟩
  | ⟨c, m, false⟩ => Lose g ⟨c, m⟩

instance : Hashable Fact where
  hash j :=
    let x := (j.cur + j.mask).toUInt64 * 0x9E3779B97F4A7C15
    let x := x ^^^ (x >>> 32)
    if j.isW then x else ~~~x

abbrev Table := Std.HashSet Fact

def TableOk (g : Geo) (t : Table) : Prop := ∀ j, j ∈ t → Holds g j

theorem Table.contains_mem (t : Table) (j : Fact) (h : t.contains j = true) : j ∈ t :=
  Std.HashSet.mem_iff_contains.mpr h

theorem tableOk_insert {g : Geo} {t : Table} {j : Fact}
    (ht : TableOk g t) (hj : Holds g j) : TableOk g (t.insert j) := by
  intro x hx
  rcases Std.HashSet.mem_insert.mp hx with h | h
  · have e := eq_of_beq h
    subst e
    exact hj
  · exact ht x h

end C4
