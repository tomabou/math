import Rank2.Forest.InnerHeight

/-! Simultaneous provision of all connected routines up to the
original number of sites. The charged routines are uniform in the
field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Polynomial

structure Suite (d k : ℕ) where
  tell : Decision.Solver d k
  showAt : Internal.Solver d k
  kernel : Kit k

abbrev Catalogue (d m : ℕ) := ∀ k, k ≤ m → Suite d k

def fee (D ε : ℝ) (k w j : ℕ) := j + blockCost k w + ⌈D*(width k:ℝ)^(9/4+ε)⌉₊
def buildFee (D ε : ℝ) (k w : ℕ) := squareCost k w + ⌈D*(width k:ℝ)^(5/2+ε)⌉₊

structure Certified {d k : ℕ} (r : Suite d k) (D ε : ℝ) (P : ℕ[X]) : Prop where
  query : ∀ w j c h, ∃ n Q, Decision.Correct r.tell n Q ∧
    examW k w j n + 1 ≤ fee D ε k w j ∧ examH k d c h Q ≤ P.eval (c+h+d+k)
  build : ∀ w c h, ∃ M N W F G n Q, Works r.kernel M N W F G ∧
    Internal.Correct r.showAt n Q ∧ searchW k M N W w n ≤ buildFee D ε k w ∧
    searchH k d M N F G c h Q ≤ P.eval (c+h+d+k)

variable {d m k w n W : ℕ} {D E ε : ℝ}

theorem cost_up (hε : 0 < ε) (_hD : 0 < D) (hE : D+1000 ≤ E)
    (hn : (n:ℝ) ≤ D*(width k:ℝ)^(9/4+ε)) :
    1000*(width k)^2+n ≤ ⌈E*(width k:ℝ)^(9/4+ε)⌉₊ := by
  have hp : (width k:ℝ)^2 ≤ (width k:ℝ)^(9/4+ε) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (width_low _) (by norm_num; linarith)
  have he := mul_le_mul_of_nonneg_right hE
    (by positivity : 0 ≤ (width k:ℝ)^(9/4+ε))
  have hh : ((1000*(width k)^2+n:ℕ):ℝ) ≤ E*(width k:ℝ)^(9/4+ε) := by
    push_cast
    linarith only [hp,hn,he]
  exact_mod_cast hh.trans (Nat.le_ceil _)

theorem work_up {A B : ℝ} (hA : 0 < A)
    (hE : B+20*(A*(2:ℝ)^(9/4+ε)) ≤ E)
    (hn : (n:ℝ) ≤ B*(width k:ℝ)^(5/2+ε))
    (hw : (W:ℝ) ≤ A*(side k:ℝ)*(side k:ℝ)^(5/4+ε)) :
    n+20*W ≤ ⌈E*(width k:ℝ)^(5/2+ε)⌉₊ := by
  have h₀ : 0 < (side k:ℝ) := by unfold side width; positivity
  rw [show A*(side k:ℝ)*(side k:ℝ)^(5/4+ε) = A*(side k:ℝ)^(9/4+ε) by
    rw [show 9/4+ε = 1+(5/4+ε) by ring, Real.rpow_add h₀ 1,Real.rpow_one,mul_assoc]] at hw
  unfold side at hw
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity),←mul_assoc] at hw
  have ht := Real.rpow_le_rpow_of_exponent_le (width_low k)
    (show 9/4+ε ≤ 5/2+ε by linarith)
  have hv := hw.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have he := mul_le_mul_of_nonneg_right hE
    (by positivity : 0 ≤ (width k:ℝ)^(5/2+ε))
  have hh : ((n+20*W:ℕ):ℝ) ≤ E*(width k:ℝ)^(5/2+ε) := by
    push_cast
    linarith only [hn,hv,he]
  exact_mod_cast hh.trans (Nat.le_ceil _)

def Available (ε : ℝ) :=
  ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m : ℕ,
    l*width m^2 ≤ d → ∃ q : Catalogue d m, ∀ k hk, Certified (q k hk) D ε P

theorem available (hε : 0 < ε) (hd : Decision.Speed ε) (hc : Internal.Speed ε) :
    Available ε := by
  obtain ⟨l,B,P,hB,h₁⟩ := hd
  obtain ⟨j,C,Q,hC,h₂⟩ := hc
  obtain ⟨a,b,A,hA,h₃⟩ := tool_speed hε
  obtain ⟨H,hH⟩ := inner_height a b P Q
  let D := B+1000+(C+20*(A*(2:ℝ)^(9/4+ε)))
  have hv : 0 < C+20*(A*(2:ℝ)^(9/4+ε)) := by positivity
  refine ⟨l+j,D,H,by unfold D; positivity,?_⟩
  intro d m hdm
  have he (k : ℕ) (hk : k ≤ m) : ∃ r : Suite d k, Certified r D ε H := by
    have hm := Nat.pow_le_pow_left (show width k ≤ width m by unfold width; omega) 2
    obtain ⟨q,n,hq,hn⟩ := h₁ d k ((Nat.mul_le_mul (Nat.le_add_right ..) hm).trans hdm)
    obtain ⟨r,t,hr,ht⟩ := h₂ d k ((Nat.mul_le_mul (Nat.le_add_left ..) hm).trans hdm)
    obtain ⟨p,W,hp,hw⟩ := h₃ k k (side k) (side k) Unit
      (by unfold side width; omega) le_rfl
      (by simp [Line,side,width]; omega) (by simp [Palette.East,Line,side,width]; omega)
    refine ⟨⟨q,r,p⟩,?_,?_⟩
    · intro w v c h
      have hh := cost_up hε hB (E := D) (by unfold D; linarith) hn
      refine ⟨n,P,hq,(exam_cost ..).trans ?_,(Nat.le_add_right ..).trans (hH ..)⟩
      unfold fee
      omega
    · intro w c h
      have hh := work_up hA (E := D) (by unfold D; linarith) ht hw
      refine ⟨_,_,_,_,_,_,_,hp,hr,(search_cost ..).trans ?_,
        (Nat.le_add_left ..).trans (hH ..)⟩
      unfold buildFee
      omega
  choose r hr using he
  exact ⟨r,hr⟩

end Rank2.Forest.Inner
