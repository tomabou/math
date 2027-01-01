import FastLDMI.ReductionMatrix

/-!
# The complete selection problem of D25W

The first block is mandatory. Every optional label supplies two unit leaves.
A legal deletion set reindexes to the complement of a parity solution. The
deletion of every label is always feasible, so the middle optimization has a
nonempty feasible family even on infeasible public instances.
-/

namespace FastLDMI.Reduction.Padding
open LDMI Finset Sum

variable {V T I K : Type} [Fintype V] [DecidableEq V] [Fintype T]
  [Fintype I] [Field K]
variable {P : Problem V K ℚ} {o : V → ℕ} {k : V ⊕ V → ℕ}

def routes (a : T ≃ V ⊕ V) (e : I ≃ V) : Axes T I ≃ (V ⊕ V) ⊕ (V ⊕ V) :=
  Equiv.sumCongr a (Equiv.sumCongr e e)

def physical (a : T ≃ V ⊕ V) (e : I ≃ V) (o : V → ℕ) (k : V ⊕ V → ℕ)
    (P : Problem V K ℚ) : Mat (Axes T I) K :=
  fun i j => attach (pad o k P) (routes a e i) (routes a e j)

def costs (e : I ≃ V) (o : V → ℕ) (P : Problem V K ℚ) : I → ℚ :=
  fun i => price o P (e i)

def recover (e : I ≃ V) (o : V → ℕ) (P : Problem V K ℚ) (d : Finset I) :=
  decode o P.f (d.image e)

def Optimal (A : Mat (Axes T I) K) (c : I → ℚ) (d : Finset I) : Prop :=
  Complete A d ∧ ∀ d' : Finset I, Complete A d' → ∑ i ∈ d, c i ≤ ∑ i ∈ d', c i

variable (a : T ≃ V ⊕ V) (e : I ≃ V)

omit [Fintype I] in
theorem axes_image (d : Finset I) :
    (axes univ d).image (routes a e) = univ.disjSum ((d.image e).disjSum (d.image e)) := by
  ext i
  rw [mem_image]
  rcases i with j | (j | j)
  · exact iff_of_true ⟨inl (a.symm j), by simp, by simp [routes]⟩ (by simp)
  · rw [inr_mem_disjSum, inl_mem_disjSum, mem_image]
    constructor
    · rintro ⟨l | (l | l), h, h'⟩ <;> simp [routes] at h h'
      exact ⟨l, h, h'⟩
    · rintro ⟨l, h, rfl⟩
      exact ⟨inr (inl l), by simpa, rfl⟩
  · rw [inr_mem_disjSum, inr_mem_disjSum, mem_image]
    constructor
    · rintro ⟨l | (l | l), h, h'⟩ <;> simp [routes] at h h'
      exact ⟨l, h, h'⟩
    · rintro ⟨l, h, rfl⟩
      exact ⟨inr (inr l), by simpa, rfl⟩

omit [Fintype V] [Fintype T] [Fintype I] in
theorem alt_physical (h : P.Good) : Alt (physical a e o k P) := by
  have u := alt_attach (alt_pad (o := o) (k := k) h)
  exact ⟨fun _ => u.diag _, fun _ _ => u.skew _ _⟩

theorem complete_iff (h : P.Good) (d : Finset I) :
    Complete (physical a e o k P) d ↔ Reg (pad o k P) (remaining (d.image e)) := by
  have rev : Reg (attach (pad o k P)) ((axes univ d).image (routes a e)) ↔
      Reg (physical a e o k P) (axes univ d) :=
    reg_image (routes a e).injective fun _ _ _ _ => rfl
  rw [Complete, ← rev, axes_image, regular_attach (alt_pad h) _ _ (subset_univ _)]
  have eq : (univ : Finset (V ⊕ V)) \ (d.image e).disjSum (d.image e) =
      remaining (d.image e) := by
    ext i
    cases i <;> simp [remaining]
  rw [eq]

theorem always (h : P.Good) : Complete (physical a e o k P) univ := by
  rw [complete_iff a e h]
  have eq : (univ : Finset I).image e = univ := by
    ext i
    exact iff_of_true (mem_image.mpr ⟨e.symm i, mem_univ _, e.apply_symm_apply _⟩) (mem_univ _)
  rw [eq, show remaining (univ : Finset V) = ∅ by ext i; cases i <;> simp [remaining]]
  exact reg_empty _

theorem legal (h : P.Good) (he : P.f.req.card % 2 = 0)
    (hk : Function.Injective k) {d : Finset I} (hd : d.image e ⊆ reps o P.f) :
    Complete (physical a e o k P) d ↔ P.Feasible (selected o P.f (d.image e)) :=
  (complete_iff a e h d).trans (regular_pad h he hk hd)

theorem encode (h : P.Good) (he : P.f.req.card % 2 = 0)
    (ho : Function.Injective o) (hk : Function.Injective k)
    {G : Finset V} (hg : P.Feasible G) :
    ∃ d : Finset I, d.image e ⊆ reps o P.f ∧ selected o P.f (d.image e) = G ∧
      Complete (physical a e o k P) d := by
  classical
  let d := (reps o P.f \ G).image e.symm
  have eq : d.image e = reps o P.f \ G := by
    simp [d, image_image, Function.comp_def]
  have hd : d.image e ⊆ reps o P.f := by rw [eq]; exact sdiff_subset
  have sel : selected o P.f (d.image e) = G := by rw [eq, cover h.frame ho hg.1.1 hg.1.2]
  exact ⟨d, hd, sel, (legal a e h he hk hd).mpr (by rwa [sel])⟩

theorem optimum (h : P.Good) (he : P.f.req.card % 2 = 0)
    (ho : Function.Injective o) (hk : Function.Injective k) {d : Finset I}
    (hd : Optimal (physical a e o k P) (costs e o P) d) :
    P.Spec (recover e o P d) := by
  have best (G : Finset V) (hg : P.Feasible G) :
      ∑ i ∈ d.image e, price o P i ≤ P.cost G - total o P ∧
      ∑ i ∈ d.image e, price o P i ≤ 0 := by
    obtain ⟨d', sub, sel, r⟩ := encode a e h he ho hk hg
    have le : ∑ i ∈ d.image e, price o P i ≤ ∑ i ∈ d'.image e, price o P i := by
      rw [sum_image e.injective.injOn, sum_image e.injective.injOn]
      exact hd.2 d' r
    exact ⟨le.trans_eq (by rw [legal_cost h sub, sel]), le.trans (legal_nonpos h sub)⟩
  rw [recover, decode]
  split
  next sub =>
    refine ⟨(legal a e h he hk sub).mp hd.1, ?_⟩
    intro G hg
    have le := (best G hg).1
    rw [legal_cost h sub] at le
    linarith only [le]
  next sub =>
    rintro ⟨G, hg⟩
    exact (illegal_pos h sub).not_ge (best G hg).2

omit [Fintype V] [Fintype I] in
/-- All charges admit integer representations of the stated magnitude. -/
theorem integral_costs (h : P.Good) (ho : Function.Injective o) {W : ℕ}
    (ints : ∀ i, ∃ j : ℕ, j ≤ W ∧ P.c i = (j : ℚ)) (sz : 2 ≤ P.f.real.card) :
    ∃ z : I → ℤ, (∀ i, costs e o P i = (z i : ℚ)) ∧
      ∀ i, (z i).natAbs ≤ 1 + P.f.real.card * W := by
  choose c wc eq using ints
  let q := ∑ i ∈ P.f.real, c i
  have qt : q ≤ P.f.real.card * W := by
    have := sum_le_sum (s := P.f.real) (fun i _ => wc i)
    simpa only [sum_const, nsmul_eq_mul] using this
  have qp : total o P = (q : ℚ) := by
    rw [total_eq h ho, Problem.cost]
    simp only [q, Nat.cast_sum, eq]
  let z := fun i : I => if e i ∈ reps o P.f then
    -((c (e i) : ℤ) + c (P.f.mate (e i))) else (1 : ℤ) + q
  refine ⟨z, fun i => ?_, fun i => ?_⟩
  · simp only [costs, price, pairPrice, penalty, eq, qp, z]
    split <;> simp
  · have u := Nat.mul_le_mul_right W sz
    have p := wc (e i)
    have r := wc (P.f.mate (e i))
    unfold z
    split <;> omega

end FastLDMI.Reduction.Padding
