import FastLDMI.Drift.Trial

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Drift
open Star Polar Global.Finder Even
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g z x r : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d u : Finset V} {l m n : ℕ}
    {w : Heavy.Problem s B f h q a}


/-- Four two-terminal profiles. -/
def F (s : Slots V) (B : Matrix V V K) (h : V) (f : V → K) :=
  low (duplicate s.hub B f 0) (other s h) (Even.pair ∅ (src V) (top h))

def P (s : Slots V) (B : Matrix V V K) (h : V) (f : V → K) (i : V) :=
  low (duplicate s.hub B f 0) (other s h) (Even.pair ∅ (src V) (rear i))

def G (s : Slots V) (B : Matrix V V K) (h : V) (g : V → K) :=
  low (duplicate s.hub B 0 g) (other s h) (Even.pair ∅ (prb V) (top h))

def Q (s : Slots V) (B : Matrix V V K) (h : V) (g : V → K) (i : V) :=
  low (duplicate s.hub B 0 g) (other s h) (Even.pair ∅ (prb V) (rear i))

theorem is_side {i : V ⊕ V} (u : d ⊆ other s h) (e : inr i ∈ pool Bool d)
    (f : ∀ i, s.hub (s.hub i) = s.hub i) : pointer s.hub i ∈ other s h := by
  cases i with
  | inl k =>
    have g := u ((in_pool _).1.mp e)
    exact outside.mpr (by rw [pointer,Sum.elim_inl,f];exact outside.mp g)
  | inr k => exact u ((in_pool _).2.mp e)

variable {t : V ⊕ V} {b : Bool}
theorem solo (e : target f g b = target z x b) :
    low (duplicate s.hub B f g) (other s h) (Even.pair ∅ (inl b) (inr t)) l ↔
    low (duplicate s.hub B z x) (other s h) (Even.pair ∅ (inl b) (inr t)) l := by
  unfold low
  refine exists_congr fun d => and_congr_right fun j => and_congr_right fun k => reg_congr ?_
  rintro (i|i) v (i'|i') m
  · rfl
  · simp [Even.pair,pool] at v;subst i;rw [duplicate,duplicate,e]
  · simp [Even.pair,pool] at m;subst i';rw [duplicate,duplicate,e]
  rfl


end
end FastLDMI.Drift
