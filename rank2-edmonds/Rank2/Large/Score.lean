import Rank2.Large.Config

/-! Analytic (uncomputed) matroid-union gains. A single projection onto
the quotient by the first colour suffices for all the configurations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Finset
variable {E : Type} [DecidableEq E] {G G' : Ground E} {S A B : Finset E}
  {n c η b : ℕ} {I J : Fin n → Finset E}

theorem Ground.subadd_family {ι : Type} [Fintype ι] (G : Ground E) (T : ι → Finset E) :
    G.r (univ.biUnion T) ≤ ∑ i, G.r (T i) := by
  classical
  generalize (univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (G.union_le _ _).trans (Nat.add_le_add_left ih _)

theorem Ground.remove_zero (G : Ground E) (A Z : Finset E) (hz : G.r Z = 0) :
    G.r (A \ Z) = G.r A := by
  refine (G.mono sdiff_subset).antisymm ?_
  have hs : A ⊆ Z ∪ (A \ Z) := by
    intro x hx
    by_cases h : x ∈ Z
    · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hx,h⟩))
  simpa [hz] using (G.mono hs).trans (G.union_le Z (A \ Z))

theorem Ground.contract_vanish (G : Ground E) (h : A ⊆ B) : (G.contract B).r A = 0 := by
  have h' := G.contract_add B A
  rw [union_eq_left.mpr h] at h'
  omega

variable [Fintype E]

theorem Pack.grow {I : Fin (n+1) → Finset E} (h : Pack G S I) (ha : A ⊆ S) :
    total I + (G.contract (I 0)).r (A \ used I) ≤ cap G S (n+1) := by
  obtain ⟨X,hX,hg,he⟩ := (G.contract (I 0)).select (A \ used I)
  let J := Function.update I 0 (I 0 ∪ X)
  have hj : Pack G S J := by
    constructor
    · intro i
      by_cases e : i = 0
      · subst i; simp only [J,Function.update_self]
        exact union_subset (h.sub _) (hX.trans (sdiff_subset.trans ha))
      · simpa only [J,Function.update_of_ne e] using h.sub i
    · have hd : ∀ i, Disjoint (I i) X := fun i =>
        disjoint_sdiff.mono (subset_biUnion_of_mem I (mem_univ i)) hX
      intro i j hij
      by_cases ei : i = 0
      · subst i
        simp only [J,Function.update_self,Function.update_of_ne (Ne.symm hij)]
        exact disjoint_union_left.mpr ⟨h.dis hij,(hd j).symm⟩
      by_cases ej : j = 0
      · subst j
        simp only [J,Function.update_self,Function.update_of_ne ei]
        exact disjoint_union_right.mpr ⟨h.dis hij,hd i⟩
      simp only [J,Function.update_of_ne ei,Function.update_of_ne ej]
      exact h.dis hij
    · intro i
      by_cases ei : i = 0
      · subst i; simp only [J,Function.update_self]; exact ((h.good 0).up hg).1
      · simpa only [J,Function.update_of_ne ei] using h.good i
  have e : total J = total I + (G.contract (I 0)).r (A \ used I) := by
    rw [total,total,Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => (I i).card)]
    simp only [J,Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
      card_union_of_disjoint ((h.good 0).up hg).2,he]
    omega
  exact e.ge.trans hj.le_cap

theorem cap_after_loss (h : ∀ A, G.r A ≤ G'.r A + b) (S : Finset E) (n : ℕ) :
    cap G S n ≤ cap G' S n + n*b := by
  obtain ⟨I,hi,he⟩ := cap_witness G S n
  choose J hj hg eq using fun i => G'.select (I i)
  have hp : Pack G' S J :=
    ⟨fun i => (hj _).trans (hi.sub i),fun {i j} hn => (hi.dis hn).mono (hj i) (hj j),hg⟩
  rw [he]
  calc
    _ ≤ ∑ i, ((J i).card+b) := sum_le_sum fun i _ => by
      rw [eq]
      exact (hi.good i).ge.trans (h _)
    _ = total J + n*b := by simp [total,sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right hp.le_cap _

theorem Near.keep {T : Finset E} (h : Near G S η I T) (hk : Pack G' S I) :
    cap G S n ≤ cap G' S n + η :=
  h.primal.trans (Nat.add_le_add_right hk.le_cap _)

variable {H : Fin (c+2) → Finset E} {T : Fin (c+1) → Finset E} {D : Fin c → Finset E}

/-- The gain is asserted as a scaled inequality to avoid floors and
signed division. No search for the best configuration is needed. -/
theorem Pieces.gain (p : Pieces G S A B η H T D)
    (hk : ∀ i, Pack G' S (config H T D i))
    (hb : b ≤ (G'.contract (first H T)).r A + 2*η) :
    (c+1) * cap G S (c+1) + b ≤ (c+1) * (cap G' S (c+1) + 4*η) + 2*η := by
  let W := G'.contract (first H T)
  let U := fun i => A \ used (config H T D i)
  have hun : W.r A ≤ ∑ i, W.r (U i) := by
    have hv : W.r (H 0) = 0 := G'.contract_vanish (show H 0 ⊆ first H T from subset_union_left)
    rw [← W.remove_zero A (H 0) hv,p.cover]
    exact W.subadd_family _
  have hi (i : Fin (c+1)) :
      cap G S (c+1) + W.r (U i) ≤ cap G' S (c+1) + 4*η := by
    have h₁ := (hk i).grow (p.inner.trans p.outer)
    rw [config_first] at h₁
    have h₂ := p.near_cap i
    unfold W U
    omega
  have hh := sum_le_sum (s := univ) fun i _ => hi i
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  rw [Nat.mul_add]
  change b ≤ W.r A + 2*η at hb
  omega

end Rank2.Large

