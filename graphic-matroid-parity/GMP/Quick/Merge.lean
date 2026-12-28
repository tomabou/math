import GMP.Quick.Origin

/-! # Composing a borrowed history cell without copying the history -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}


def splice (a : Store) (p : Atlas) (i L b : ℕ) : Run Atlas :=
  borrow a i (fun _ c => compose p c L b)

def patch (a : Store) (p : Atlas) (path : Route) (L b : ℕ) : Run Atlas :=
  branch (ret path.1) (fun _ => splice a p path.2.2.2 L b) (fun _ => ret p)

attribute [local irreducible] Tour.compose History.borrow

theorem splice_checked {i L b : E → ℕ} {p : E → Atlas}
    (hi : View F i) (hl : View F L) (hb : View F b) (hp : View F p) :
    Checked F (fun z : E × Store => keep z
      (splice z.2 (p z.1) (i z.1) (L z.1) (b z.1))) := by
  unfold splice
  apply checkedBorrow (f := fun e _ c => compose (p e) c (L e) (b e)) hi
  exact checkedCompose (.comp (.fst .arg) hp) (.snd (.snd .arg))
    (.comp (.fst .arg) hl) (.comp (.fst .arg) hb)

theorem patch_checked {L b : E → ℕ} {p : E → Atlas} {u : E → Route}
    (hl : View F L) (hb : View F b) (hp : View F p) (hu : View F u) (mv : Move F p) :
    Checked F (fun z : E × Store => keep z.2
      (patch z.2 (p z.1) (u z.1) (L z.1) (b z.1))) := by
  unfold patch
  apply branchKeep
  · exact .value .bit (.fst (.comp (.fst .arg) hu))
  · exact .output (splice_checked (.snd (.snd (.snd hu))) hl hb hp) (.split .snd .arg)
  exact .value (.comp .swap (.split .arg mv))

end GMP.Tour.Quick
