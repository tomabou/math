import LDMI.Parity
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Padding the mandatory-index parity problem

Choose one label per real pair by the fixed enumeration order. Unused labels
are reserved for compulsory vertices and for dummy vertices. All labels have
two endpoints. The first kind of deletion earns the price of one real pair,
whereas every other deletion costs more than the total prices of all real
pairs. Consequently a minimum can contain a reserved deletion only if the
original problem has no feasible answer.
-/

namespace FastLDMI.Reduction.Padding
open LDMI Finset

variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
variable {f : Frame V} {o : V → ℕ} {a b d : Finset V}

def reps (o : V → ℕ) (f : Frame V) : Finset V :=
  f.real.filter fun i => o i < o (f.mate i)

def endpoints (f : Frame V) (a : Finset V) := a ∪ a.image f.mate

def selected (o : V → ℕ) (f : Frame V) (d : Finset V) := endpoints f (reps o f \ d)

def decode (o : V → ℕ) (f : Frame V) (d : Finset V) :=
  if d ⊆ reps o f then some (selected o f d) else none

omit [DecidableEq V] [Fintype V] in
@[simp] theorem mem_reps {i : V} : i ∈ reps o f ↔ i ∈ f.real ∧ o i < o (f.mate i) :=
  mem_filter

omit [DecidableEq V] [Fintype V] in
theorem reps_sub : reps o f ⊆ f.real := filter_subset _ _

omit [Fintype V] in
theorem mate_out (hf : f.Ok) {i : V} (h : i ∈ reps o f) : f.mate i ∉ reps o f := by
  intro hm
  have a := (mem_reps.mp h).2
  have b := (mem_reps.mp hm).2
  rw [hf.inv] at b
  exact a.not_ge b.le

omit [Fintype V] in
theorem representative (hf : f.Ok) (ho : Function.Injective o) {i : V} (hi : i ∈ f.real) :
    i ∈ reps o f ∨ f.mate i ∈ reps o f := by
  have ne : o (f.mate i) ≠ o i := ho.ne (hf.paired.ne hi)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact Or.inr (mem_reps.mpr ⟨hf.paired.mem hi, by rwa [hf.inv]⟩)
  · exact Or.inl (mem_reps.mpr ⟨hi, gt⟩)

omit [Fintype V] in
theorem mem_endpoints (hf : f.Ok) {i : V} :
    i ∈ endpoints f a ↔ i ∈ a ∨ f.mate i ∈ a := by
  rw [endpoints, mem_union, mem_image]
  exact or_congr Iff.rfl ⟨fun ⟨j, hj, e⟩ => (hf.exchange.mp e) ▸ hj,
    fun hi => ⟨_, hi, hf.inv i⟩⟩

omit [Fintype V] in
theorem endpoints_choose (hf : f.Ok) (h : a ⊆ reps o f) :
    endpoints f a ⊆ f.real ∧ Paired f.mate (endpoints f a) := by
  have sub : endpoints f a ⊆ f.real := by
    intro i hi
    rcases (mem_endpoints hf).mp hi with hi | hi
    · exact reps_sub (h hi)
    exact hf.mate_real.mp (reps_sub (h hi))
  refine ⟨sub, hf.paired.restrict sub ?_⟩
  intro i hi
  rw [mem_endpoints hf, hf.inv, or_comm]
  exact (mem_endpoints hf).mp hi

omit [Fintype V] in
theorem disjoint_endpoints (hf : f.Ok) (h : a ⊆ reps o f) :
    Disjoint a (a.image f.mate) := by
  rw [disjoint_left]
  intro i hi hm
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
  exact mate_out hf (h hj) (h hi)

omit [Fintype V] in
theorem endpoints_union (f : Frame V) (a b : Finset V) :
    endpoints f (a ∪ b) = endpoints f a ∪ endpoints f b := by
  simp only [endpoints, image_union]
  ext
  simp only [mem_union]
  tauto

omit [Fintype V] in
theorem cover (hf : f.Ok) (ho : Function.Injective o) (ha : a ⊆ f.real)
    (hp : Paired f.mate a) : selected o f (reps o f \ a) = a := by
  have eq : reps o f \ (reps o f \ a) = reps o f ∩ a := by ext; grind
  rw [selected, eq]
  ext i
  rw [mem_endpoints hf, mem_inter, mem_inter]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · simpa only [hf.inv i] using hp.mem h
  · intro h
    exact (representative hf ho (ha h)).imp (fun r => ⟨r, h⟩) (fun r => ⟨r, hp.mem h⟩)

variable {P : Problem V K ℚ}

def pairPrice (P : Problem V K ℚ) (i : V) := P.c i + P.c (P.f.mate i)

def total (o : V → ℕ) (P : Problem V K ℚ) := ∑ i ∈ reps o P.f, pairPrice P i

def penalty (o : V → ℕ) (P : Problem V K ℚ) := 1 + total o P

def price (o : V → ℕ) (P : Problem V K ℚ) (i : V) : ℚ :=
  if i ∈ reps o P.f then -pairPrice P i else penalty o P

omit [Fintype V] in
theorem price_nonneg (h : P.Good) {i : V} (hi : i ∈ reps o P.f) :
    0 ≤ pairPrice P i :=
  add_nonneg (h.nonneg _ (reps_sub hi)) (h.nonneg _ (h.frame.paired.mem (reps_sub hi)))

omit [Fintype V] in
theorem total_nonneg (h : P.Good) : 0 ≤ total o P :=
  sum_nonneg (fun _ hi => price_nonneg h hi)

omit [Fintype V] in
theorem cost_endpoints (h : P.Good) (sub : a ⊆ reps o P.f) :
    P.cost (endpoints P.f a) = ∑ i ∈ a, pairPrice P i := by
  rw [Problem.cost, endpoints, sum_union (disjoint_endpoints h.frame sub),
    sum_image h.frame.inv.injective.injOn, ← sum_add_distrib]
  rfl

omit [Fintype V] in
theorem total_eq (h : P.Good) (ho : Function.Injective o) :
    total o P = P.cost P.f.real := by
  have e : endpoints P.f (reps o P.f) = P.f.real := by
    have := cover h.frame ho (a := P.f.real) (Subset.refl _) h.frame.paired
    simpa only [selected, sdiff_eq_empty_iff_subset.mpr (reps_sub (o := o) (f := P.f)),
      sdiff_empty] using this
  exact (cost_endpoints h (Subset.refl _)).symm.trans (congrArg P.cost e)

omit [Fintype V] in
theorem legal_cost (h : P.Good) (hd : d ⊆ reps o P.f) :
    ∑ i ∈ d, price o P i = P.cost (selected o P.f d) - total o P := by
  have e : ∑ i ∈ d, price o P i = - ∑ i ∈ d, pairPrice P i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => if_pos (hd hi)
  rw [e, selected, cost_endpoints h (sdiff_subset : reps o P.f \ d ⊆ _)]
  have eq := sum_sdiff hd (f := pairPrice P)
  unfold total
  linarith only [eq]

omit [Fintype V] in
theorem legal_nonpos (h : P.Good) (hd : d ⊆ reps o P.f) :
    ∑ i ∈ d, price o P i ≤ 0 := by
  apply sum_nonpos
  intro i hi
  rw [price, if_pos (hd hi)]
  exact neg_nonpos.mpr (price_nonneg h (hd hi))

omit [Fintype V] in
theorem illegal_pos (h : P.Good) (hd : ¬d ⊆ reps o P.f) :
    0 < ∑ i ∈ d, price o P i := by
  let r := reps o P.f
  let a := d ∩ r
  let b := d \ r
  have ha : a ⊆ r := inter_subset_right
  have hb : b.Nonempty := sdiff_nonempty.mpr hd
  have hu : a ∪ b = d := by ext; simp [a,b]; tauto
  have dis : Disjoint a b := disjoint_left.mpr (by intro i hi hj; exact (mem_sdiff.mp hj).2 (ha hi))
  have eq : ∑ i ∈ b, price o P i = ∑ _i ∈ b, penalty o P :=
    sum_congr rfl fun _ hi => if_neg (mem_sdiff.mp hi).2
  have lower : penalty o P ≤ ∑ i ∈ b, price o P i := by
    obtain ⟨j, hj⟩ := hb
    rw [eq]
    exact single_le_sum (f := fun _ => penalty o P)
      (fun _ _ => add_nonneg zero_le_one (total_nonneg h)) hj
  have nn : 0 ≤ P.cost (selected o P.f a) := by
    have sub := (endpoints_choose h.frame
      (sdiff_subset : reps o P.f \ a ⊆ _)).1
    exact sum_nonneg fun _ hi => h.nonneg _ (sub hi)
  rw [← hu, sum_union dis, legal_cost h ha]
  unfold penalty at lower
  linarith only [nn, lower]

end FastLDMI.Reduction.Padding
