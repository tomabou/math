import Rank2.Forest.Secant
import Rank2.Assembly.Compose

/-! Uniform provision of strip products and merges. The jump and merge
programs are fixed jointly for every strip width, before any trial is
run. Their bounds use the current width, not the largest permitted one. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Merge Polynomial Secant Micro

variable {m d M U : ℕ} {J : Type} [Fintype J] {ε D : ℝ}
    {P Q : ℕ[X]} {E : Engine d m J}

def boost (ε D : ℝ) (U s : ℕ) : ℕ :=
  ⌈D*(width U:ℝ)^ε * (width s:ℝ)^(1/4+ε)⌉₊

structure Built (E : Engine d m J) (M U : ℕ) (ε D : ℝ) (P Q : ℕ[X]) : Prop where
  sites : m ≤ M
  slide : ∀ s, 2*width s ≤ M → ∀ h, ∃ w F G, Works (E.jump s) M (2*width s) w F G ∧
    w ≤ M * width s * boost ε D U s ∧
    jumpH M (2*width s) F G h + entryH M (2*width s) F G h ≤ P.eval (h+M)
  pair : ∀ s u, s ≤ u → u ≤ U → ∃ w, Merges (E.merge s u) w Q ∧
    w ≤ width u * width s * boost ε D U s

theorem width_low (s : ℕ) : 1 ≤ (width s:ℝ) := by
  exact_mod_cast show 1 ≤ width s by unfold width; omega

theorem boost_mono {s t : ℕ} (hε : 0 < ε) (hD : 0 < D) (hs : s ≤ t) :
    boost ε D U s ≤ boost ε D U t := by
  unfold boost
  have hw : (width s:ℝ) ≤ width t := by
    exact_mod_cast show width s ≤ width t by unfold width; omega
  gcongr

theorem work_of_scaled {A : ℝ} {s u t w : ℕ}
    (hε : 0 < ε) (hA : 0 < A) (hd : A ≤ D) (hu : u ≤ U)
    (hw : (w:ℝ) ≤ A * t * (width u:ℝ)^ε * (width s:ℝ)^(5/4+ε)) :
    w ≤ t * width s * boost ε D U s := by
  have hD := hA.trans_le hd
  have hs := width_low s
  have hi : (width u:ℝ) ≤ width U := by
    exact_mod_cast show width u ≤ width U by unfold width; omega
  rw [show 5/4+ε = 1+(1/4+ε) by ring, Real.rpow_add (by linarith : 0 < (width s:ℝ)),
    Real.rpow_one] at hw
  have hr : A * (width u:ℝ)^ε * (width s:ℝ)^(1/4+ε) ≤ boost ε D U s := by
    apply le_trans _ (Nat.le_ceil _)
    gcongr
  have h := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (t:ℝ)*width s)
  exact_mod_cast show (w:ℝ) ≤ t * (width s:ℝ) * boost ε D U s by linarith only [hw,h]

theorem engine_speed (hε : 0 < ε) (hp : PairSpeed 2 3 ε) :
    ∃ (l : ℕ) (D : ℝ) (P Q : ℕ[X]), 0 < D ∧
    ∀ (d m M U : ℕ) (J : Type) [Fintype J],
      Fintype.card (Palette.East m J) ≤ M → l*width U ≤ d →
      ∃ E : Engine d m J, Built E M U ε D P Q := by
  obtain ⟨c,e,A,hA,hj⟩ := tool_speed hε
  obtain ⟨P,hP⟩ := jump_height c e
  obtain ⟨l,B,Q,hB,hq⟩ := hp
  let F := A * (2:ℝ)^(5/4+ε)
  have hF : 0 < F := by unfold F; positivity
  refine ⟨l,F+B,P,Q,by positivity,?_⟩
  intro d m M U J _ hM hd
  have hj' (s : ℕ) := hj m s (max M (2*width s)) (2*width s) J
    (by unfold width; omega) (le_max_right _ _) (by
      simp only [Line,Fintype.card_prod,Fintype.card_fin,width]
      omega) (hM.trans (le_max_left ..))
  choose j w hworks hw using hj'
  have hm' (s u : ℕ) : ∃ q : Merge.Pair d s 2 u 3, s ≤ u → u ≤ U →
      ∃ t, Merges q t Q ∧ t ≤ width u * width s * boost ε (F+B) U s := by
    by_cases hs : s ≤ u ∧ u ≤ U
    · obtain ⟨q,t,ha,hb⟩ := hq d s u
        ((Nat.mul_le_mul_left _ (show width u ≤ width U by unfold width; omega)).trans hd) hs.1
      refine ⟨q,fun _ _ => ⟨t,ha,work_of_scaled hε hB (by linarith) hs.2 ?_⟩⟩
      rw [Real.rpow_add (by have := width_low u; linarith : 0 < (width u:ℝ)),
        Real.rpow_one,← mul_assoc B] at hb
      exact hb
    · exact ⟨.tab fun _ => .lit false,fun hv hu => (hs ⟨hv,hu⟩).elim⟩
  choose q hmerge using hm'
  refine ⟨⟨j,q⟩,?_,?_,hmerge⟩
  · simp only [Palette.East,Line,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hM
    omega
  · intro s hs h
    have ht := hworks s
    have hv := hw s
    rw [max_eq_left hs] at ht hv
    refine ⟨_,_,_,ht,work_of_scaled (u := 0) hε hF (by linarith) (Nat.zero_le _) ?_,
      hP h M _ hs⟩
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),Nat.cast_ofNat] at hv
    rw [show width 0 = 1 by rfl,Nat.cast_one,Real.one_rpow,mul_one]
    unfold F
    linarith only [hv]

end Rank2.Forest.Circuit
