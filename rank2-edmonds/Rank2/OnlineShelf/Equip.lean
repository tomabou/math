import Rank2.OnlineShelf.Pick

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section
namespace Rank2.OnlineShelf
open Online Online.Ordinal
open Forest Forest.Bristle Forest.Space Meso.Delay Code Run Internal Internal.Bundle
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}
open scoped Classical
variable {p : ℕ} {Y : Memory m p}

variable [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] {h h' : ℕ}
    {ε D : ℝ} {P : Polynomial ℕ} {e : I → Line m} {r : Bristle.Index Y}
    {g : Gauge K} {U : Matrix I (Line m) K} {L : Matrix (Fin n) (Line m) K}
    {C : Mid m K} {R : EntryTable m p K} {q : Handler m n p a} {x : Held m n p a K}

variable {z : A K} {u : Code A (Cells Y r (Ballot.targets Y k))}
    {v : Probe p K} {y : Code A (Forecast.Rows m)}

def shelves (r : Bristle.Index Y) (S : Finset Y.nodes) (u : Code A (Cells Y r S))
    (y : Code A (Forecast.Rows m)) (j : Y.nodes) : Shelf A m :=
  { keys := Fin (r j).1
    finite := inferInstance
    column := (r j).2
    order := Fin.val
    bank := fun i t => if hj : j ∈ S then
      Forecast.project Y.cover (panel r S u j hj t) y i ((r j).2 t)
      else .lit false }

omit [DecidableEq I] in
theorem equipped (hr : Certified Y k e U r)
    (ha : Meets (u.run (height g) z) (array C r (Ballot.targets Y k)) 0 0)
    (hc : Small g h C) (hv : Y.forest.Valid C (R*v) R)
    (hy : Cost g y z (PredictionCode.measured Y.cover.parent C (R*v) (levels m)) 0 h) :
    Reserve.Equipped Y g z (shelves r (Ballot.targets Y k) u y) (C*Y.forest.Q C (R*v)) e U k 20 (4*h+7) := by
  intro j hj
  refine ⟨?_,hr.hits j hj,?_⟩
  · change Fintype.card (Fin (r j).1) ≤ _
    rw [Fintype.card_fin]
    exact (hr.bound j).trans (inside_bound _ _)
  intro i hi t
  have ht : (r j).2 t ∈ ({(r j).2 t} : Finset (Line m)) := Finset.mem_singleton_self _
  dsimp only [shelves]
  rw [dite_eq_left hj]
  exact Meso.Cache.projected hv hy ht (shows ha hc j hj t i hi)

def append (M : Code A B) (p : Select (Both A B) I) : Select A I :=
  Flow.keep M (p.bind fun i => .send i .fst)

omit [Fintype I] [DecidableEq I] in
theorem appended {M : Code A B} {p : Select (Both A B) I} {r : B K} {T : I → Prop}
    (hm : Meets (M.run (height g) z) r w h)
    (hp : Selects g p (z,r) T c b) :
    Selects g (append M p) z T (w+c) (max h b) := by
  refine Arrives.keep hm ?_
  refine (Arrives.bind (v:=0) (b:=0) hp ?_).weaken (by omega) (by omega)
  rintro j _ ⟨hj,rfl⟩
  exact Arrives.send (y:=z) ⟨rfl,le_rfl,le_rfl⟩ ⟨hj,rfl⟩

end Rank2.OnlineShelf

