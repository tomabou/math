import GMP.Quick.Invariant

/-! # Gathering the current forward table -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}


def gather (q : Info) (a : Store) : Run Table :=
  Cost.bind (Cost.add q.2.1 1) fun count =>
  Cost.bind (doubled q.2.1) fun width =>
  Cost.bind (origin q.1) fun base =>
  Cost.bind (loop count (tick q a) (0,width,base)) fun z =>
    ret z.2.2.1

private theorem invoke {Y Z X : Type} {e : E → X} {i : E → ℕ} {p : ℕ → Run Y}
    {f : E → Y → Run Z} (v : View F i) (ok : Checked F p)
    (work : Checked F (fun u : E × Y => keep (e u.1) (f u.1 u.2))) :
    Checked F (fun u => keep (e u) (Cost.bind (p (i u)) (f u))) :=
  .invoke .index v ok work

attribute [local irreducible] Cost.loop tick

theorem loop_checked : Checked F (fun z : ((Info × Store) × Piece) × ℕ =>
    keep z.1.1 (loop z.2 (tick z.1.1.1 z.1.1.2) z.1.2)) := by
  refine checkedDynamic (E := Info × Store) (S := Piece) (body := fun u => tick u.1 u.2) ?_
  have mv : Move F (fun z : ℕ × ((Info × Store) × ℕ) × Piece =>
    (z.2.1.2,z.1,z.2.1.1,z.2.2)) := by certify_cost
  have back : Move F (fun z : ℕ × (Info × Store) × Piece =>
    ((z.2.1,z.1),z.2.2)) := by certify_cost
  exact .input mv (.output (.frame tick_checked) back)

attribute [local irreducible] origin doubled

theorem gather_checked :
    Checked F (fun z : Info × Store => keep z (gather z.1 z.2)) := by
  unfold gather
  apply letKeep
  · certify_cost
  apply invoke (p := doubled) (i := fun z : (Info × Store) × ℕ => z.1.1.2.1) (by certify_cost) checkedDoubled
  apply invoke (p := origin) (i := fun z : ((Info × Store) × ℕ) × ℕ => z.1.1.1.1) (by certify_cost) origin_checked
  have mv : Move F (fun z : (((Info × Store) × ℕ) × ℕ) × Atlas =>
    ((z.1.1.1,0,z.1.2,z.2),z.1.1.2)) := by certify_cost
  have out : Move F (fun z : (Info × Store) × Piece => (z.1,z.2.2.2.1)) :=
    .split .arg (.comp .snd (.comp .snd .fst))
  exact .input mv (.pipe loop_checked (.value out))

end GMP.Tour.Quick
