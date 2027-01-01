import FastLDMI.Numeric.Cuts

/-!
# Parity and the existence of the next obstruction

Prices at a common vertex have the same parity. A stopped chart therefore
has slack at least two on every feasible pair there. If the tree has only
one vertex, a feasible completion supplies at least one such pair by
refinement of its support.
-/

namespace FastLDMI.Numeric.Tree

open Finset LDMI Scaling

variable {T V I K : Type} {B C : Tree T V} {U t : Finset T} {d : V → ℕ}
    {S : Chart T I K} {p : T → ℤ} {i j : T}

def Aligned (B : Tree T V) (U : Finset T) (p : T → ℤ) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, (p i + p j - (B.distance i j : ℤ)) % 2 = 0

theorem Aligned.same (h : B.Aligned U p) (hi : i ∈ U) (hj : j ∈ U)
    (eq : B.pos i = B.pos j) : (p i + p j) % 2 = 0 := by
  simpa [metric_eq eq] using h _ hi _ hj

theorem Aligned.transfer (h : B.Aligned U p) (eq : B.Equivalent C U) : C.Aligned U p := by
  intro i hi j hj
  rw [← eq.distances i hi j hj]
  exact h _ hi _ hj

theorem Aligned.shorten [DecidableEq V] (h : B.Aligned U p) (s : B.Shape)
    (legal : B.Legal d) :
    (B.shorten d).Aligned U (fun i => p i + B.prices d i) := by
  intro i hi j hj
  have old := h _ hi _ hj
  simp only [prices]
  by_cases e : B.pos i = B.pos j
  · rw [metric_eq e] at old
    rw [metric_eq (B:=B.shorten d) e,e]
    omega
  · obtain ⟨k,w⟩ := s.path legal (s.placed i) (s.placed j) e
    change (B.shorten d).distance i j + _ = B.distance i j at w
    omega

theorem Aligned.forward [DecidableEq T] [DecidableEq I] (h : B.Aligned S.live S.price)
    (M : Mat (Axes T I) K) (t : Finset T) (f : Finset I) (a : ℕ) :
    B.Aligned (S.forward M t f a).live (S.forward M t f a).price := by
  intro i hi j hj
  obtain ⟨li,ni⟩ := mem_sdiff.mp hi
  obtain ⟨lj,nj⟩ := mem_sdiff.mp hj
  simpa [Chart.forward,ni,nj] using h i li j lj

variable [Fintype T] [Fintype I] [Field K] [DecidableEq T] [DecidableEq I]
    {b z : I → ℤ} {o : Finset I} {v : V} {g : ℤ}

omit [Fintype T] [Fintype I] [DecidableEq T] [Field K] in
theorem even_fee (sign : S.Signed (marked b z) o) (d : Finset I) :
    (∑ i ∈ d, S.fee i) % 2 = 0 := by
  induction d using Finset.induction_on with
  | empty => simp
  | @insert i d hi ih =>
    have fee : S.fee i % 2 = 0 := by
      rw [show S.fee = _ from sign,change]
      unfold marked price
      split <;> omega
    rw [sum_insert hi]
    omega

theorem AtGap.pos (w : B.AtGap S v g) (sign : S.Signed (marked b z) o)
    (a : B.Aligned S.live S.price) (nn : S.nonneg) (stop : S.stopped) :
    2 ≤ g := by
  obtain ⟨i,j,f,ne,eq,eq',valid,rfl⟩ := w
  have ev := even_fee sign f
  have same := a.same (valid.1 (by simp)) (valid.1 (by simp)) (eq.trans eq'.symm)
  have lower := nn _ _ valid
  have nonzero : S.gap {i,j} f ≠ 0 :=
    fun z => stop _ _ ⟨valid,z⟩ (card_pair ne)
  rw [Chart.gap,sum_pair ne] at lower nonzero ⊢
  omega

theorem even_live (alt : Alt S.mat) (feasible : ∃ f, S.valid S.live f) :
    S.live.card % 2 = 0 := by
  obtain ⟨_,_,reg⟩ := feasible
  have k := reg.even alt
  rw [axes_card] at k
  omega

theorem pair_exists (alt : Alt S.mat) (feasible : ∃ f, S.valid S.live f)
    (live : 0 < S.live.card) : ∃ i j f, i ≠ j ∧ S.valid {i,j} f := by
  obtain ⟨_,_,reg⟩ := feasible
  by_contra no
  have z : S.live = ∅ := by
    refine refine_axes alt reg (P:=fun t _ => t = ∅) ?_ ?_
    · intro t ht f _ r k
      rcases k with zero|two
      · exact card_eq_zero.mp zero
      obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp two
      exact False.elim (no ⟨i,j,f,ne,ht,r⟩)
    · intro _ _ _ _ _ _ a b
      simp [a,b]
  rw [z,card_empty] at live
  omega

theorem Shape.single_gap (sh : B.Shape) (alt : Alt S.mat)
    (feasible : ∃ f, S.valid S.live f) (live : 0 < S.live.card)
    (one : B.verts.card = 1) (hv : v ∈ B.verts) : ∃ g, B.AtGap S v g := by
  obtain ⟨i,j,f,ne,valid⟩ := pair_exists alt feasible live
  obtain ⟨w,eq⟩ := card_eq_one.mp one
  have e (i : T) : B.pos i = v := by
    have h := sh.placed i
    rw [eq,mem_singleton] at hv h
    exact h.trans hv.symm
  exact ⟨_,i,j,f,ne,e i,e j,valid,rfl⟩

end FastLDMI.Numeric.Tree
