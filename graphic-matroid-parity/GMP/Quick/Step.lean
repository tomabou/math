import GMP.Quick.Merge

/-! # One bit of the prefix -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}


abbrev Info := ℕ × ℕ × ℕ
abbrev Piece := ℕ × ℕ × Atlas
abbrev Arg := Route × Atlas × ℕ × ℕ

def tick (q : Info) (a : Store) (i : ℕ) (w : Piece) : Run Piece :=
  Cost.bind (History.forward q.2.1 q.2.2 i w.1 w.2.1) fun path =>
  Cost.bind (Cost.add q.2.1 1) fun b =>
    keep path.2.1 (keep path.2.2.1 (patch a w.2.2 path q.1 b))

attribute [local irreducible] patch

theorem tick_checked : Checked F (fun z : ℕ × (Info × Store) × Piece =>
    keep z.2.1 (tick z.2.1.1 z.2.1.2 z.1 z.2.2)) := by
  have run : Checked F (fun x : Arg × Store => keep x.2
      (patch x.2 x.1.2.1 x.1.1 x.1.2.2.1 x.1.2.2.2)) :=
    patch_checked (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))
      (.fst (.snd .arg)) (.fst .arg) (.comp .snd .fst)
  unfold tick
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  have mv : Move F (fun z : ((ℕ × (Info × Store) × Piece) × Route) × ℕ =>
      ((z.1.1.2.1.1,z.1.2.2.1,z.1.2.2.2.1),
       (z.1.2,z.1.1.2.2.2.2,z.1.1.2.1.1.1,z.2),z.1.1.2.1.2)) := by certify_cost
  have back : Move F (fun z : (Info × ℕ × ℕ) × Store × Atlas =>
      ((z.1.1,z.2.1),z.1.2.1,z.1.2.2,z.2.2)) := by certify_cost
  exact .input mv (.output (.frame run) back)

end GMP.Tour.Quick
