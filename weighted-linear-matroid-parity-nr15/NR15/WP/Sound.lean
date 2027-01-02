import NR15.WP.Source

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Source
open Atlas
variable {x₁ x₂ : Head F} {pair : Duo F} {msg : Msg F}
  {p q o : Atlas R V A} {rows : Rows}

open Run.Flow
variable {B : ℕ} {K ρ : ℝ} {conf : Params}
  {a₀ : Args F} {s₀ u₀ : State F} {z₀ : Reply F}

theorem valid (d : 0 < conf.1.2) (l : (conf.1.2:ℝ) ≤ ρ)
    (a : Args F) (v : top a = conf) :
    let b := update a
    b.1.1.1 = conf ∧ b.1.2 ≤ load conf/conf.1.2+1 ∧
      (toll a:ℝ)+1 ≤ ((conf.1.1:ℝ)+1)+((b.1.2:ℝ)+1-(pull (need a.1):ℝ))*ρ := by
  have m : (pull (need a.1):ℝ) ≤ 1 := by unfold pull;split <;> simp
  have n : 0 ≤ ρ := (Nat.cast_nonneg _).trans l
  have t := mul_nonneg (sub_nonneg.mpr m) n
  unfold update toll
  split
  · obtain ⟨i,j⟩ := threshold conf d a v
    refine ⟨v,j,?_⟩
    have x := (Nat.cast_le (α:=ℝ)).mpr i
    rw [Nat.cast_mul] at x
    change ((depth a+cost a:ℕ):ℝ)+1 ≤ _+((offset a:ℝ)+1-(pull (need a.1):ℝ))*ρ
    rw [depth,v,Nat.cast_add]
    linarith only [t,x,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (offset a))]
  unfold monitor
  split
  · refine ⟨v,Nat.zero_le _,?_⟩
    simp only [depth,v,Nat.cast_zero];linarith
  refine ⟨v,Nat.zero_le _,?_⟩
  simp only [depth,v,Nat.cast_zero];linarith

theorem sound (F : Type) [Field F] [DecidableEq F] (sn : 0 < n)
    (d : 0 < conf.1.2) (l : (conf.1.2:ℝ) ≤ ρ) (v : 0 < B)
    (t : ((load conf/conf.1.2+1:ℕ):ℝ)*ρ + B*((conf.1.1:ℝ)+1)+B ≤ K) :
    (gear F).Sound (setup F conf B) real (WP.blank F) (WP.blank F) n B K ρ := by
  have h : (1:ℝ) ≤ B := by exact_mod_cast v
  have q : 0 ≤ ρ := (Nat.cast_nonneg _).trans l
  refine ⟨v,by exact le_trans (le_add_of_nonneg_left (by positivity)) t,q,h,
    ⟨rfl,trivial,rfl,?_⟩,fun _ _ => le_rfl,t,fun e => False.elim (sn.ne' e),?_,?_⟩
  · simp [setup]
  · intro a o x
    obtain ⟨w,b,m⟩ := valid d l (a,x) o
    exact ⟨w,b,trivial,by simpa [gear,setup] using m⟩
  intro s _ w _ y t r
  change (B:ℝ) + Flow.load (fun _ => 0) w ≤ t at r
  have b : (B:ℝ) ≤ t := by simpa [Flow.load] using r
  exact display _ _ (h.trans b) b y

end Source
end NR15.WP
