import FastLDMI.Tier.Reform.Evaluate

/-!
# Pivot and adaptive replay on a report

The source plane is represented by an isometry and may have active
auxiliaries with a singular principal block. Only the union of those
auxiliaries and the selected physical entries must be regular.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Reform
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier TimeSplit
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j H N M u a : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)} {i : Fin k}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {o : Adapt.Output K k m} {U : Sweep.Tables K k m}
  {S₀ T₀ B C ε : ℝ} {g : Kernels}

structure Solution (e : V ≃ Fin m) (F : Jobs V K k) (q : V → ℤ) (D : Finset (Fin m))
    (X : Square K m k) (A : Polar.Change (Fin m) K) (v : Archive K k m) : Prop where
  pivot : Trial.Projection A D v.matrix
  rows : ∃ R, Trial.Answers e F X D R ∧ Correct e F q D R v.matrix v

structure Conditions (g : Kernels) (ε S T B C : ℝ) (m N H M u a : ℕ) : Prop where
  bank : Realizes g ε S T B C
  pos : 0 < m
  size : GridSize m m + 2 ≤ N
  thin : N ≤ M^2
  wide : N ≤ u^4
  positive : 0 < a
  depth : H ≤ a^4 ∨ m ≤ a^4

theorem Conditions.scale (z : Conditions g ε S₀ T₀ B C m N H M u a) (h : k ≤ m) :
    Redo.Scale g ε S₀ T₀ B C m k N H M u a :=
  ⟨z.bank,z.pos,by have := z.size; unfold GridSize at this; omega,
    h,z.thin,z.wide,z.positive,z.depth⟩

def cost (B C ε : ℝ) (N m k H M u a d : ℕ) (mode : Adapt.Mode) :=
  Trial.pivotCost B C ε N m k d M u mode + 1 +
  (3 + (Trial.cost B C ε N m k d u M mode + 1 + price C ε N m k H u a mode))

variable [DecidableEq K]

def run (g : Kernels) (pos : 0 < m) (mode : Adapt.Mode) (H : ℕ)
    (e : V ≃ Fin m) (F : Jobs V K k) (q : V → ℤ) (D : Finset (Fin m))
    (X : Square K m k) := do
  let w ← Trial.pivot g F X D
  let Y ← snd w
  let R ← Trial.solve g e F X D
  evaluate g pos mode H e F q D R Y

omit [Fintype V] in
theorem run_spec (z : Conditions g ε S₀ T₀ B C m N H M u a)
    (p : Pull (Material.Pending.decode X) (mandatory F k) A)
    (h : Geometry e F H) (t : Trial.Tests e F X D) (w : Shows (A * graph D 0) ∅)
    (q : V → ℤ) (mode : Adapt.Mode) :
    (run g z.pos mode H e F q D X).Ensures (Solution e F q D X A)
      (cost B C ε N m k H M u a (D.card+(mandatory F k).card) mode) := by
  have i := z.scale h.size
  have l : GridSize m k+2 ≤ N := by
    have := z.size; have := h.size; unfold GridSize at *; omega
  obtain ⟨u₀,c⟩ := Trial.pivot_spec z.bank p h.size z.pos l z.thin z.wide D mode
  obtain ⟨v,f⟩ := Trial.solve_spec z.bank p.alt h.ordered t h.size l z.thin z.wide mode
  have r := u₀.showAt (u₀.test.mpr w)
  unfold run cost
  apply after_time c
  apply after_time (show (Pulse.snd (Trial.pivot g F X D).val).time ≤ 2 from le_rfl)
  apply after_time f
  exact (evaluate_spec i h t v q _ mode).post fun _ b => by
    exact ⟨by rw [b.base]; exact r,_,v,by rw [b.base]; exact b⟩

end
end FastLDMI.Tier.Reform
