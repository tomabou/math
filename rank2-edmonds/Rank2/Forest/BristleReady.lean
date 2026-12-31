import Rank2.Forest.BristlePart

/-! A cabinet of fresh complementary strips supplies the same
restricted reads as a cache of dynamically maintained strips. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Bristle
open Elim Code Run Polynomial Thin Internal Space Canvas Meso.Cache Meso.Delay
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    {m p k h : ℕ} {A : Wire} {Y : Memory m p} {e : I → Line m} {r : Index Y}
    {g : Gauge K} {U : Matrix I (Line m) K} {x : A K}
    {C : Mid m K} {R : EntryTable m p K} {v : Probe p K}
    {s : Cabinet r} {z : s.wire K} {a : Code A s.wire} {y : Code A (Forecast.Rows m)}

def panel (s : Cabinet r) (a : Code A s.wire) (j : Y.nodes) :
    Bank A (Line m) (Line m) :=
  let b := (s.get j (by simp)).2
  fun i l =>
    if hi : i ∈ lines (Y.forest.set j) then
      if hl : l ∈ needs Y (cols r j) then
        Code.get (.seq a b) ⟨i,hi⟩ ⟨l,hl⟩
      else .lit false
    else .lit false

omit [DecidableEq I] in
theorem shows (hs : Stored g (Expected r C) s z)
    (ha : Meets (a.run (height g) x) z 0 0)
    (hc : Small g h C) (j : Y.nodes) (i : Line m) (hi : Y.forest.set j i.1 = true)
    (l : Line m) (hl : l ∈ needs Y (cols r j)) :
    Gives g (panel s a j i l) x (C i l) 4 h := by
  have hmem : j ∈ (Finset.univ : Finset Y.nodes).toList := by simp
  obtain ⟨M,hM,he⟩ := hs j hmem
  unfold Expected at he
  subst M
  have hu := get_meets ⟨i,in_lines.mpr hi⟩ ⟨l,hl⟩ (seq_meets ha hM)
  simp only [panel,dite_eq_left (in_lines.mpr hi),dite_eq_left hl]
  exact ⟨hu.weaken le_rfl (Nat.zero_le _),hc _ _⟩

def shelves (s : Cabinet r) (a : Code A s.wire) (y : Code A (Forecast.Rows m))
    (j : Y.nodes) : Shelf A m :=
  { keys := Fin (r j).1
    finite := inferInstance
    column := (r j).2
    order := Fin.val
    bank := fun i t => Forecast.project Y.cover (panel s a j) y i ((r j).2 t) }

omit [DecidableEq I] in
theorem equips (hr : Certified Y k e U r) (hs : Stored g (Expected r C) s z)
    (ha : Meets (a.run (height g) x) z 0 0)
    (hc : Small g h C) (hv : Y.forest.Valid C (R*v) R)
    (hy : Cost g y x (PredictionCode.measured Y.cover.parent C (R*v) (levels m)) 0 h) :
    Reserve.Equipped Y g x (shelves s a y) (C*Y.forest.Q C (R*v)) e U k 20 (4*h+7) := by
  intro j hj
  refine ⟨?_,hr.hits j hj,?_⟩
  · change Fintype.card (Fin (r j).1) ≤ _
    rw [Fintype.card_fin]
    exact (hr.bound j).trans (inside_bound _ _)
  intro i hi t
  have ht : (r j).2 t ∈ cols r j := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact Meso.Cache.projected hv hy ht (shows hs ha hc j i hi)

end Rank2.Forest.Bristle
