import Rank2.Forest.ChargeLedger
import Rank2.Forest.Provided

/-!
# A full pass family from the two arithmetic parameter choices

The fixed-size programs do not receive the rank gap or the
potential. These appear only in correctness and resource bounds.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Finance Internal Space Meso Code Run Circuit Polynomial
open scoped Classical

variable {m n p d : ℕ} {ε η : ℝ}

theorem small (hf : Supplied η) (he : η ≤ 1) (ht : Tariffs.small ε η) :
    SmallPhase ε := by
  obtain ⟨f,c,rfl,hf⟩ := hf
  obtain ⟨L,D,hD,ht⟩ := ht (coefficient f)
  obtain ⟨P,hP⟩ := Upper.phase f L
  refine ⟨c,D,P,hD,?_⟩
  rintro d n p m ⟨hn,hp,hd⟩
  obtain ⟨T⟩ := hf d m p hp hd
  obtain ⟨b,i,w,u,H,r,hh,hH,hw,_⟩ := ht m
  let j : Design m n p := ⟨true,1,b,i,w,u,H,r,hh,hn,hp,none⟩
  refine ⟨Numerical.phase T j,Numerical.duration (multiplier f m) j T,?_,?_⟩
  · exact Numerical.phase_ok (costs he T j) (fun _ _ => hP j hH _ d _)
  · exact (Nat.cast_le.mpr (duration T j)).trans hw

theorem stationary (hf : Supplied η) (he : η ≤ 1) (ht : Tariffs.small ε η) :
    Station.Speed ε := by
  obtain ⟨f,c,rfl,hf⟩ := hf
  obtain ⟨L,D,hD,ht⟩ := ht (coefficient f)
  obtain ⟨P,hP⟩ := Upper.still f L
  refine ⟨c,D,P,hD,?_⟩
  intro d m p hd hp A B Y k
  obtain ⟨T⟩ := hf d m p hp hd
  obtain ⟨b,i,w,u,H,r,hh,hH,_,hw⟩ := ht m
  let j : Design m 0 p := ⟨true,1,b,i,w,u,H,r,hh,Nat.zero_le _,hp,none⟩
  exact ⟨Still.call Y T j k,Still.serves (costs he T j) rfl (fun _ _ => hP j hH _ _ d)
    (fun Z => (Nat.cast_le.mpr (Finance.stationary T j Y Z)).trans (hw _))⟩

theorem enlarge {q : Phase d n p m} {i k w : ℕ} {P : ℕ[X]}
    (hq : PhaseOK q i w P) (h : i ≤ k) : PhaseOK q k w P := by
  intro K _ _ g b h' z a s x r L C R hz ha hx hs
  obtain ⟨y,hy,hb,he⟩ := hq K g b h' z a s x r L C R hz ha hx hs
  exact ⟨y,hy,hb,he.imp_right (fun ht => ht.trans (Nat.add_le_add_left h _))⟩

theorem medium (hs : ∀ η : ℝ, 0 < η → Supplied η)
    (ht : ∀ {α β x : ℝ}, Stripe.MiddleBand α β x →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ Tariffs.medium α β x ε η) :
    MidPhase ε := by
  intro α β x h
  obtain ⟨η,hη,he,ht⟩ := ht h
  obtain ⟨f,c,rfl,hf⟩ := hs η hη
  obtain ⟨L,D,hD,ht⟩ := ht (coefficient f)
  obtain ⟨P,hP⟩ := Upper.phase f L
  refine ⟨c,D,P,hD,?_⟩
  rintro d n p m k ⟨hn,hp,hd⟩ h₁ h₂
  obtain ⟨T⟩ := hf d m p hp hd
  obtain ⟨b,i,w,u,H,r,hh,hH,hw⟩ := ht m k h₁ h₂
  let j : Design m n p := ⟨false,k,b,i,w,u,H,r,hh,hn,hp,none⟩
  refine ⟨Numerical.phase T j,Numerical.duration (multiplier f m) j T,?_,?_⟩
  · exact enlarge (Numerical.phase_ok (costs he T j) (fun _ _ => hP j hH _ d _)) (Nat.sub_le k 1)
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (duration T j)) (Nat.cast_nonneg _)).trans hw

end Rank2.Forest.Epoch

