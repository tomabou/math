import NR15.Flag.Circuit
import NR15.Flag.Passage

/-!
A bridge from the order calculation to the counting argument. The
input can be an arbitrary linear combination of the arms. Consecutive
stages can use a different order and a different system of tests.
-/
set_option autoImplicit false
noncomputable section

namespace NR15.Flag
open Polynomial Finset NR15.Flag.Order

variable {K E I : Type*} [CommRing K]

/-- A switch occurs only if the old source cannot be reused. The
restriction to one colour and adjustment at a new axis are recorded by
the lift of the two source values. -/
structure Change (C : Circuit K E I) (i j : I) (S T : Set E) where
  x : E → K
  y : E → K
  u : K
  v : K
  before : Set E
  reuse : T ⊆ S
  post : T ⊆ before
  xvalue : ∀ e ∈ T, C.value e i = u * x e
  yvalue : ∀ e ∈ T, C.value e j = v * y e
  lift : ∀ e ∈ before, ∃ f ∈ T, x e = x f ∧ y e = y f
  change : ¬ Circuit.Proportional before x y

/-- Select one nonzero comparison from each successive interval. -/
structure Segments (C : Circuit K E I) where
  n : ℕ
  arm : ℕ → I
  post : ℕ → Set E
  good : ∀ j < n, C.Good (arm j) (post j)
  change : ∀ j, j+1 < n → Change C (arm j) (arm (j+1)) (post j) (post (j+1))

namespace Segments
variable [IsDomain K] {C : Circuit K E I} (s : Segments C) {i j : ℕ}

theorem rise (h : i+1 < s.n) : C.d (s.arm i) < C.d (s.arm (i+1)) := by
  let a := s.change _ h
  exact (s.good i (by omega)).next (s.good _ h) a.reuse a.xvalue a.yvalue
    a.post a.lift a.change

theorem diff (v : i ≤ j) (h : j < s.n) :
    C.d (s.arm i) + (j-i) ≤ C.d (s.arm j) := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero v]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le v with e|e
    · rw [e]; simp
    have := ih (by omega) (by omega)
    have := s.rise h
    omega

theorem front (h : i < s.n) : i ≤ C.d (s.arm i) := by
  have := s.diff (Nat.zero_le i) h
  omega

theorem back (h : i < s.n) : s.n-i-1 ≤ C.R - C.d (s.arm i) := by
  have := s.diff (i:=i) (j:=s.n-1) (by omega) (by omega)
  have e : C.d (s.arm (s.n-1)) ≤ C.R := Nat.sub_le _ _
  omega

end Segments

/-- A single homogeneous response on the side input of the actual
retirement. The degree is the number of nonempty side children. -/
structure Stage (K E I : Type*) [CommRing K] where
  C : Circuit K E I
  arms : Finset I
  older : Set I
  tests : Set E
  vanish : ∀ e ∈ tests, ∀ k ∈ arms, k ∈ older → C.result e k = 0
  input : I → K
  cost : ℕ

namespace Stage
variable (s : Stage K E I)
def out (e : E) := ∑ i ∈ s.arms, s.input i * (s.C.result e i).coeff s.cost
def prior := ∀ i ∈ s.arms, i ∉ s.older → s.input i = 0
def earlier := ∀ e ∈ s.tests, s.out e = 0
def live := ∃ e, s.out e ≠ 0

theorem keep (u : s.prior) : s.earlier := by
  intro e he
  apply sum_eq_zero
  intro i hi
  by_cases k : i ∈ s.older
  · rw [s.vanish e he i hi k,coeff_zero,mul_zero]
  · rw [u _ hi k,zero_mul]

/-- An input after the copy can depend only on tests annihilating the
earlier output, via an arbitrary finite linear combination. -/
def Continues (z : Stage K E I) :=
  ∀ i ∈ z.arms, i ∉ z.older → ∃ t : Finset E, ∃ a : E → K,
    (∀ e ∈ t, e ∈ s.tests) ∧ z.input i = ∑ e ∈ t, a e * s.out e

theorem forward {s z : Stage K E I} (h : s.Continues z) (p : s.earlier) : z.prior := by
  intro i hi b
  obtain ⟨t,a,m,eq⟩ := h i hi b
  rw [eq]
  exact sum_eq_zero (fun e he => by rw [p _ (m e he),mul_zero])

/-- Endpoints can be on either side of a run of zero coefficients.
For zero-based index j the margin is min (j-1) (n-j-1). -/
structure Bracket (L : ℕ) where
  segments : Segments s.C
  j : ℕ
  index : j < segments.n
  left : s.tests ⊆ segments.post (j-1)
  right : ∀ e ∈ segments.post j, ∀ k ∈ s.arms, k ∈ s.older → s.C.result e k = 0
  scale : L ≤ margin (j+1) (segments.n-j)

variable [IsDomain K] {s} {L : ℕ}

theorem Bracket.cheap (w : s.Bracket L) (a : s.cost < L) : s.earlier := by
  intro e he
  have l := w.scale
  unfold margin at l
  have m := w.index
  have n : w.j-1 < w.segments.n := by omega
  have b := w.segments.front n
  have d := w.segments.good _ n
  apply sum_eq_zero
  intro i _
  rw [(d.lower (w.left he) i) _ (by omega : s.cost < s.C.d (w.segments.arm (w.j-1))),
    mul_zero]

theorem Bracket.zero (w : s.Bracket L) (a : s.cost < L) (u : s.prior) :
    ∀ e, s.out e = 0 := by
  intro e
  have l := w.scale
  unfold margin at l
  have b := w.segments.back w.index
  have d := w.segments.good _ w.index
  apply sum_eq_zero
  intro i hi
  by_cases k : i ∈ s.older
  · have t := d.upper (k:=i) (fun e he => w.right e he i hi k) e
    rw [t s.cost (by omega),mul_zero]
  · rw [u _ hi k,zero_mul]

theorem Bracket.nonzero (w : s.Bracket L) (a : s.cost < L) (v : s.live) :
    ¬ s.prior := by
  obtain ⟨e,h⟩ := v
  exact fun u => h (w.zero a u e)

end Stage

variable [IsDomain K]

theorem stage_passage (S : ℕ → Stage K E I) (n L : ℕ) (hit : ℕ → Prop)
    (v : ∀ i < n, (S i).live) (carry : ∀ i < n, (S i).Continues (S (i+1)))
    (marker : ∀ i < n, hit i → Nonempty ((S i).Bracket L)) :
    Passage (range n) (fun i => (S i).cost) hit (fun i => (S i).prior) L := by
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj h prior
    have m := mem_range.mp hj
    clear hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq|lt
      · rwa [← eq]
      exact Stage.forward (carry _ (by omega)) ((S j).keep (ih lt (by omega)))
  · intro i hi d a
    have m := mem_range.mp hi
    obtain ⟨w⟩ := marker i m d
    exact Stage.forward (carry i m) (w.cheap a)
  · intro i hi d a
    have m := mem_range.mp hi
    obtain ⟨w⟩ := marker i m d
    exact w.nonzero a (v i m)

theorem stage_overlap (S : ℕ → Stage K E I) (n L : ℕ) (hit : ℕ → Prop) [DecidablePred hit]
    (v : ∀ i < n, (S i).live) (carry : ∀ i < n, (S i).Continues (S (i+1)))
    (marker : ∀ i < n, hit i → Nonempty ((S i).Bracket L)) :
    L * #((range n).filter hit) ≤ L + ∑ i ∈ range n, (S i).cost :=
  (stage_passage S n L hit v carry marker).count

end NR15.Flag
