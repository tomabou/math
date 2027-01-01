module

public import Delta.KernelCost

/-! Kernel procedure postcondition, reindexing and one-by-one termination. -/
@[expose] public section

namespace Delta
open Matrix View Polynomial
noncomputable section

variable {W F I J K V : Type*} [Field F] [Fintype J] [Fintype K] [Fintype V]
    {Γ Δ : View W F} {G : W → Matrix I J F[X]} {s : J → ℕ}
    {r : Rate} {n D : ℕ}

def KResult (G : W → Matrix I J F[X]) (s : J → ℕ) (K : Type*) [Fintype K]
    (Γ : View W F) : Prop :=
  (∀ w, Γ.live w → ¬Onto (G w)) ∨
  ∃ (U : W → Matrix J K F[X]) (t : K → ℕ), Γ.HasP U ∧ mass t ≤ mass s ∧
    ∀ w, Γ.live w → BasisFor (G w) (U w) ∧ Bound (U w) s t

theorem KResult.cols (k : KResult G s K Γ) (e : V ≃ K) : KResult G s V Γ := by
  rcases k with f | ⟨U,t,hU,ht,g⟩
  · exact .inl f
  · exact .inr ⟨_,t ∘ e,hU.sub id e, (mass_equiv _ _).le.trans ht,fun w hw =>
      ⟨(g w hw).1.cols e, (g w hw).2.sub id e⟩⟩

omit [Fintype V] in
theorem KResult.rows (e : V ≃ I) (k : KResult (fun w => (G w).submatrix e id) s K Γ) :
    KResult G s K Γ := by
  rcases k with f | ⟨U,t,hU,ht,g⟩
  · exact .inl fun w hw hg => f w hw ((Onto.rowEquiv e).mpr hg)
  · exact .inr ⟨U,t,hU,ht,fun w hw => ⟨BasisFor.rowEquiv e (g w hw).1, (g w hw).2⟩⟩

omit [Fintype K] in
private theorem scalar_action (A : Matrix I J F[X]) (j : J) (hj : ∀ l, l = j)
    (x : J → RatF F) (i : I) :
    (over A *ᵥ x) i = inc F (A i j) * x j := by
  unfold Matrix.mulVec dotProduct
  exact Fintype.sum_eq_single j fun l hl => (hl (hj _)).elim

private theorem scalar_basis (A : Matrix I J F[X]) (i : I) (j : J)
    (hi : ∀ l, l = i) (hj : ∀ l, l = j) (hz : IsEmpty K) (hn : A i j ≠ 0) :
    BasisFor A (0 : Matrix J K F[X]) := by
  have ha := inc_ne.mpr hn
  refine ⟨?_, Matrix.mul_zero _, ?_, ?_⟩
  · intro y
    refine ⟨fun _ => y i / inc F (A i j), ?_⟩
    funext l
    rw [hi l, scalar_action A j hj, mul_div_cancel₀ _ ha]
  · intro a b _
    exact funext fun k => isEmptyElim k
  · intro x hx
    have he := congrFun hx i
    rw [scalar_action A j hj, Pi.zero_apply] at he
    have h : x = 0 := funext fun l => by
      rw [hj l]; exact (mul_eq_zero.mp he).resolve_left ha
    exact ⟨0, by rw [mulVec_zero,h]⟩

variable [Fintype I]

theorem scalar_kernel (G : W → Matrix I J F[X]) (s : J → ℕ) (K : Type*) [Fintype K]
    (hi : Fintype.card I = 1) (hj : Fintype.card J = 1) (hk : Fintype.card K = 0)
    (hs : mass s ≤ D) (hG : Γ.HasP G) (b : ∀ w, Γ.live w → Bound (G w) 0 s) :
    Plan r Γ (D+1) (KResult G s K) := by
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hi
  obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp hj
  have he := Fintype.card_eq_zero_iff.mp hk
  let f := fun k : Fin (D+1) => fun w => (G w i j).coeff k
  refine (Plan.search (f := f) (r := r) (Γ := Γ) (fun k => hG _ _ _)).post ?_ |>.weaken (by simp)
  rintro Δ h (⟨k,hk'⟩|hzero)
  · refine .inr ⟨fun _ => 0,0,Δ.pzero,by simp [mass],fun w hw => ⟨?_,fun _ _ => Fits.zero⟩⟩
    apply scalar_basis _ i j hi hj he
    intro hz
    exact hk' w hw (by simp [f,hz])
  · refine .inl fun w hw ho => ?_
    have hz : G w i j = 0 := by
      ext k
      rw [coeff_zero]
      by_cases hl : k ≤ D
      · exact hzero ⟨k,Nat.lt_succ_of_le hl⟩ _ hw
      · exact coeff_eq_zero_of_natDegree_lt
          ((((b w (h.1 w hw)) i j).erase.trans (mass_le s j)).trans_lt (hs.trans_lt (lt_of_not_ge hl)))
    obtain ⟨x,hx⟩ := ho 1
    have hh := congrFun hx i
    rw [scalar_action _ j hj, hz, map_zero, zero_mul, Pi.one_apply] at hh
    exact zero_ne_one hh

end
end Delta
