import GMP.Quick.Pick

/-! # A constant-time reader after each update -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

open GMP.Panels.Thick
open GMP.Near.Geo
open GMP.Panels (Bit)
variable {d R : ℕ} {f : ℕ → ℕ} {buf : Sparse}


def rank (z : State) (t : ℕ) : Run ℕ :=
  Cost.bind (Cost.read z.1.1.1 t (0,0)) fun v =>
  Cost.bind (Cost.add v.2 1) fun y =>
  Cost.bind (pick z.2.1.1 z.2.1.2 y z.2.2.2) fun j =>
  Cost.bind (Cost.read z.2.2.1 j (0,0,0)) fun edge =>
  Cost.bind (Cost.sub v.2 edge.1) fun distance =>
    Cost.bind (Cost.add edge.2.1 distance) ret

abbrev Work := ((State × ℕ) × ℕ × ℕ) × ℕ

attribute [local irreducible] pick

theorem read_work : Checked Bit (fun z : Work => keep z
    (pick z.1.1.1.2.1.1 z.1.1.1.2.1.2 z.2 z.1.1.1.2.2.2)) := by
  let U := (((Data × Key) × ℕ) × ℕ × ℕ) × ℕ
  have mv : Move Bit (fun z : Work =>
      (((((z.1.1.1.1,z.1.1.1.2.1,z.1.1.1.2.2.1),z.1.1.2),z.1.2),z.2),z.1.1.1.2.2.2)) := by
    certify_cost
  have back : Move Bit (fun z : (U × Sparse) × ℕ =>
      (((((z.1.1.1.1.1.1,z.1.1.1.1.1.2.1,z.1.1.1.1.1.2.2,z.1.2),z.1.1.1.1.2),z.1.1.1.2),
      z.1.1.2),z.2)) := by
    unfold U
    certify_cost
  have work : Checked Bit (fun z : U × Sparse => keep z
      (pick z.1.1.1.1.2.1.1 z.1.1.1.1.2.1.2 z.1.2 z.2)) := by
    exact pick_checked (R := fun z : U => z.1.1.1.2.1.1)
      (N := fun z : U => z.1.1.1.2.1.2) (y := fun z : U => z.2)
      (by unfold U; certify_cost) (by unfold U; certify_cost) (by unfold U; certify_cost)
  exact .input mv (.output work back)

private theorem scanned {X Y Z : Type} {p : X → Run ℕ}
    {e : X → Y} {f : X → ℕ → Run Z}
    (read : Checked Bit (fun u => keep u (p u)))
    (post : Checked Bit (fun u : X × ℕ => keep (e u.1) (f u.1 u.2))) :
    Checked Bit (fun u => keep (e u) (Cost.bind (p u) (f u))) :=
  .pipe read post

theorem rank_checked : RankReader Bit rank := by
  unfold RankReader rank
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  apply scanned read_work
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  exact .value (by certify_cost)

end GMP.Tour.Quick
