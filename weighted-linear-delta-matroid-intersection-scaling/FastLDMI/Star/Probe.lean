import FastLDMI.Star.Duplicate
import FastLDMI.Star.Resolvent

/-!
# Kernel equations for the duplicated test

At nonzero parameters, annihilation by the two probes is the only
possible obstruction to nonsingularity.
-/

open LDMI Matrix Finset Sum
open scoped Matrix
namespace FastLDMI.Star.System
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F] {S : System V F}
  {u : V → F} {x : Points V → F}

def test (S : System V F) (u : V → F) :=
  shifted (duplicate S.hub S.B S.c u) univ (fun i => (S.z i)⁻¹)

def signal (S : System V F) (u : V → F) (x : Points V → F) :=
  combo S.c u x + S.B *ᵥ combine S.hub x

theorem is_null (nz : ∀ i, S.z i ≠ 0) :
    Null (S.test u) univ x ↔
      (S.c ⬝ᵥ combine S.hub x = 0 ∧ u ⬝ᵥ combine S.hub x = 0) ∧
      (∀ i, x (inr (inl i)) = -(S.z i * S.signal u x i)) ∧
      (∀ i, x (inr (inr i)) = S.z i * S.signal u x (S.hub i)) := by
  have h (i : V) : mv (S.test u) x (inr (inl i)) = 0 ↔
      x (inr (inr i)) = S.z i * S.signal u x (S.hub i) := by
    rw [test,interior,extra_h,sub_eq_zero,inv_mul_eq_iff_eq_mul₀ (nz i)]
    rfl
  have a (i : V) : mv (S.test u) x (inr (inr i)) = 0 ↔
      x (inr (inl i)) = -(S.z i * S.signal u x i) := by
    rw [test,interior,extra_u,sub_eq_zero,neg_mul,neg_eq_iff_eq_neg,inv_mul_eq_iff_eq_mul₀ (nz i),
      mul_neg]
    rfl
  have ℓ (b : Bool) : mv (S.test u) x (inl b) = target S.c u b ⬝ᵥ combine S.hub x :=
    terminal .. 
  refine ⟨fun g => ?_,fun g => ⟨by intro i hi; simp at hi,?_⟩⟩
  · exact ⟨⟨(ℓ false).symm.trans (g.2 _ (mem_univ _)),
      (ℓ true).symm.trans (g.2 _ (mem_univ _))⟩,
      fun i => (a i).mp (g.2 _ (mem_univ _)),fun i => (h i).mp (g.2 _ (mem_univ _))⟩
  · rintro (b|(i|i)) _
    · rw [ℓ]; cases b; exact g.1.1; exact g.1.2
    · exact (h i).mpr (g.2.2 i)
    · exact (a i).mpr (g.2.1 i)

theorem joint (nz : ∀ i, S.z i ≠ 0) (g : Null (S.test u) univ x) :
    combine S.hub x = x (inl false) • S.w + x (inl true) • (S.Q *ᵥ u) := by
  have e := (is_null nz).mp g
  have h : combine S.hub x = S.L *ᵥ S.signal u x :=
    combine_arms _ _ _ _ e.2.1 e.2.2
  rw [signal,mulVec_add] at h
  have k := S.unique h
  rw [mulVec_mulVec,combo,mulVec_add,mulVec_smul,mulVec_smul] at k
  exact k

theorem test_reg (nz : ∀ i, S.z i ≠ 0) (pass : u ⬝ᵥ S.w ≠ 0) : Reg (S.test u) univ := by
  intro x hx
  have g := (is_null nz).mp hx
  have e := joint nz hx
  have h := g.1
  rw [e,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,annihilate,alternate S.altQ S.c u,alternating S.altQ] at h
  change (_ = 0 ∧ _ = 0) at h
  have a : x (inl false) = 0 := by
    have b := h.2
    simpa [smul_eq_mul,mul_eq_zero,pass] using b
  have b : x (inl true) = 0 := by
    unfold w at pass
    simpa [smul_eq_mul,mul_eq_zero,pass] using h.1
  rw [a,b,zero_smul,zero_smul,add_zero] at e
  have v : S.signal u x = 0 := by simp [signal,combo,a,b,e]
  intro i
  rcases i with b'|(i|i)
  · cases b'; exact a; exact b
  · rw [g.2.1,v]; simp
  · rw [g.2.2,v]; simp


def answer (S : System V F) : Points V → F
  | inl false => 1
  | inl true => 0
  | inr (inl i) => -(S.z i * S.y i)
  | inr (inr i) => S.z i * S.y (S.hub i)

theorem answer_null (nz : ∀ i, S.z i ≠ 0) (fail : u ⬝ᵥ S.w = 0) :
    Null (S.test u) univ S.answer := by
  have e : combine S.hub S.answer = S.w := by
    rw [w_vec]
    exact combine_arms _ _ _ _ (fun _ => rfl) (fun _ => rfl)
  have y : S.signal u S.answer = S.y := by
    rw [signal,e,y_vec,combo]
    simp [answer]
  rw [is_null nz,e,y]
  exact ⟨⟨S.annihilate,fail⟩,fun _ => rfl,fun _ => rfl⟩

theorem test_iff (nz : ∀ i, S.z i ≠ 0) :
    Reg (S.test u) univ ↔ u ⬝ᵥ S.w ≠ 0 := by
  refine ⟨fun h bad => ?_,test_reg nz⟩
  exact one_ne_zero (h S.answer (answer_null nz bad) (inl false))

end FastLDMI.Star.System
