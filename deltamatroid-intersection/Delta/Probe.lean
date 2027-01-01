module

public import Delta.Companion

/-! Repeated squaring and nonsingularity tests for the monic search. The
certificate is uniform even for an unknown array of candidate matrices. -/
@[expose] public section

namespace Delta
namespace Seed
open Matrix Finset View SplitField
noncomputable section

variable {W F : Type*} [Field F] {Γ Δ : View W F} {l : ℕ} {A : W → Sq F l}
    {n m p c : ℕ}

theorem powering (ha : Γ.Mat A) (h : n ≤ 2^m) :
    BuildMat raw Γ (4*box l*m) fun w => (A w)^n := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero] at h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl|rfl
    · exact Plan.pure fun i j => (Γ.unit i j).congr fun _ _ => by simp
    · simpa using ha.build (r := raw) (n := 0)
  | succ m ih =>
    rw [pow_succ] at h
    have hc : 4*box l*(m+1) = 4*box l*m+(2*box l+2*box l) := by ring
    rw [hc]
    refine (ih (n := n/2) (by omega)).bind ?_
    intro Δ d hv
    refine (product hv hv).bind ?_
    intro Θ e h₂
    rcases Nat.mod_two_eq_zero_or_one n with he|he
    · exact h₂.build.congr fun w _ => by rw [← pow_add,show n/2+n/2 = n by omega]
    · exact (product h₂ (ha.mono (d.trans e))).congr fun w _ => by
        rw [← pow_add,← pow_succ,show n/2+n/2+1 = n by omega]

def Knows (Γ : View W F) (P : W → Prop) :=
  (∀ w, Γ.live w → P w) ∨ (∀ w, Γ.live w → ¬ P w)

theorem Knows.mono {P : W → Prop} (h : Knows Γ P) (d : Γ ≤ Δ) : Knows Δ P :=
  h.imp (fun h w hw => h _ (d.1 w hw)) fun h w hw => h _ (d.1 w hw)

theorem knows_all {I : Type*} [Fintype I] {P : I → W → Prop}
    (h : ∀ i, Plan raw Γ c fun Δ => Knows Δ (P i)) :
    Plan raw Γ (Fintype.card I*c) fun Δ => Knows Δ (fun w => ∀ i, P i w) := by
  refine (Plan.uniform (P := fun i Δ => Knows Δ (P i)) (fun _ _ _ d x => x.mono d) h).post ?_
  intro Δ _ all
  by_cases hn : ∃ i, ∀ w, Δ.live w → ¬P i w
  · obtain ⟨i,f⟩ := hn
    exact .inr fun w hw H => f w hw (H i)
  · exact .inl fun w hw i => (all i).resolve_right (fun y => hn ⟨i,y⟩) w hw

theorem unit_test (ha : Γ.Mat A) :
    Plan raw Γ (44*box l) fun Δ => Knows Δ (fun w => IsUnit (A w)) := by
  rw [show 44*box l = 40*box l+(2*box l+(box l+box l)) by ring]
  refine (generalized ha).bind ?_
  rintro Δ d ⟨L,hL,p⟩
  refine (product (ha.mono d) hL).bind ?_
  intro Λ e h
  refine (minus h (B := fun _ => 1) (fun i j => Λ.unit i j)).bind ?_
  intro Θ f z
  refine (is_zero z).post ?_
  rintro Ξ g (ok|bad)
  · refine .inl fun w hw => Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨L w,sub_eq_zero.mp (ok w hw)⟩)
  · refine .inr fun w hw hu => bad w hw ?_
    apply sub_eq_zero.mpr
    exact hu.mul_right_cancel (by rw [p w ((e.trans (f.trans g)).1 w hw),Matrix.one_mul])

theorem period_test (ha : Γ.Mat A) (h : n ≤ 2^m) :
    Plan raw Γ (50*box l*(m+1)) fun Δ => Knows Δ (fun w => IsUnit ((A w)^n-A w)) := by
  have hc : 4*box l*m + (box l+44*box l) ≤ 50*box l*(m+1) := by
    linarith only [Nat.zero_le (box l*m),Nat.zero_le (box l)]
  refine Plan.weaken ((powering ha h).bind ?_) hc
  intro Δ d hM
  exact (minus hM (ha.mono d)).bind fun _ _ hh => unit_test hh

theorem candidate_test (ha : Γ.Mat A) (hp : 0 < p) (hm : p^l ≤ 2^m) :
    Plan raw Γ (l*(50*box l*(m+1))) fun Δ => Knows Δ (fun w => Pass l p (A w)) := by
  have he : l*(50*box l*(m+1)) = Fintype.card (Fin l)*(50*box l*(m+1)) := by simp
  rw [he]
  unfold Pass
  refine knows_all (P := fun j : Fin l => fun w => 0 < j.val → IsUnit ((A w)^(p^j.val)-A w)) ?_
  intro j
  by_cases hj : 0 < j.val
  · simp only [hj,true_implies]
    exact period_test ha ((Nat.pow_le_pow_right hp j.isLt.le).trans hm)
  · exact Plan.pure (.inl fun _ _ h => (hj h).elim)

end
end Seed
end Delta
