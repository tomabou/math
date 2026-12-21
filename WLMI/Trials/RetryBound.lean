import WLMI.Trials.OuterCandidate
import WLMI.Trials.OneCode

/-! # Bounding the cost of simulation over the original field -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Epilogue
open LV Model Dummy Border Skin.Final Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {r n u d a b l t D N J H B L i k : ℕ}
namespace Resources
variable (R : Resources)

def overheadFactor := 20*((Scalar.price R.q + 1)*beta R.N^7)^2

theorem charges (h : Domain r n) :
    let l := width R.N n
    let u := Scalar.rate R.q l
    let m := R.overheadFactor * logR r ^ 14
    u+1 ≤ m ∧ (l+1)^2 ≤ m ∧ pace u ≤ m := by
  have hh := h.width_bound R.N
  let v := (Scalar.price R.q+1)*beta R.N^7*logR r^7
  have hv : 0 < beta R.N*logR r := by omega
  have h₁ : Scalar.rate R.q (width R.N n)+1 ≤ v := by
    have := Nat.pow_le_pow_left hh 7
    unfold v Scalar.rate
    rw [mul_assoc,← mul_pow,add_mul,one_mul]
    have hh' := Nat.mul_le_mul_left (Scalar.price R.q) this
    have hh'' := pow_pos hv 7
    omega
  have h₂ : width R.N n+1 ≤ v := by
    unfold v
    rw [mul_assoc,← mul_pow]
    exact hh.trans ((le_self_pow₀ hv (by decide : 7 ≠ 0)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : R.overheadFactor * logR r^14 = 20*v^2 := by unfold v overheadFactor; ring
  dsimp only; rw [he]
  have h₃ := Nat.pow_le_pow_left h₁ 2
  have h₄ := Nat.pow_le_pow_left h₂ 2
  have h₅ := le_self_pow₀ (by omega : 1 ≤ v) (by decide : 2 ≠ 0)
  unfold pace
  omega

def part := (40000*579+R.initial)*R.overheadFactor
def fee (r n : ℕ) := Skin.Final.quota r n (width R.N n) (Scalar.rate R.q (width R.N n))
  (budget R.initial R.degree n r)

theorem simulation (h : Domain r n) :
    R.fee r n ≤ R.part * volume n r (R.degree+14) := by
  obtain ⟨hu,hl,ht⟩ := R.charges h
  have hv : (Dummy.size r n+1)*(r+1) ≤ 579*2*volume n r R.degree := by
    have ha := size_le h.fit; have := h.pos; have := h.len
    refine le_trans (Nat.mul_le_mul (by omega : Dummy.size r n+1 ≤ 579*n)
      (by omega : r+1 ≤ 2*r)) ?_
    exact le_trans (le_of_eq (show 579*n*(2*r)=579*2*(n*r) by ring))
      (Nat.mul_le_mul_left _ (size_volume h.pos _ _))
  unfold fee Skin.Final.quota
  rw [mul_assoc 10000]
  refine (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 10000 hv) (Nat.add_le_add hu hl))
    (Nat.mul_le_mul ht (le_refl (budget R.initial R.degree n r)))).trans_eq ?_
  unfold budget part volume
  rw [pow_add]
  ring

def attempt := 5000000+2*(40000+400*MM.sqFactor R.q)*1156+8*R.part

theorem delivery (h : Domain r n) :
    twoFee r n (Rapid.reduction R.q r) (Rapid.product R.q (Dummy.size r n) r) (R.fee r n)
      ≤ budget R.attempt (R.degree+14) n r := by
  have hp : volume n r 48 ≤ volume n r (R.degree+14) := Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (log_pos h.pos) (by have := R.large; omega))
  have hu := (Rapid.check_le R.q h.pos (size_ge r n)).trans
    (Nat.mul_le_mul_left _ ((small h.pos h.fit).trans (Nat.mul_le_mul_left _ hp)))
  rw [as_volume]
  refine (two_aux R.q h.pos h.fit _).trans ?_
  rw [mul_assoc 5000000]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5000000 (size_volume h.pos n (R.degree+14)))
    (Nat.mul_le_mul_left 2 hu)) (Nat.mul_le_mul_left 8 (R.simulation h))).trans_eq ?_
  unfold attempt; ring

end Resources
end WLMI.Epilogue
end

/-! # Uniform cost of trying all three alphabet sources -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
namespace WLMI.Epilogue
open LV Model Dummy Border Skin.Final Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {r n u d a b l t D N J H B L i k : ℕ}
namespace Resources
variable (R : Resources)
open WLMI.Uniform

def copies := 512*(beta R.N)^2
def allFee := 8*R.attempt
def coefficient := afterCost R.copies R.allFee
def exponent := R.degree+14+(2+1)

theorem multipliers (h : Domain r n) (hh : d ≤ 2*width R.N n) :
    multiplier d ≤ R.copies * logR r^2 := by
  have hu := hh.trans (Nat.mul_le_mul_left 2 ((Nat.le_succ _).trans (h.width_bound R.N)))
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hu)
    (Nat.mul_le_mul_left 8 hu))).trans_eq ?_
  unfold copies
  ring

theorem oneBound (h : Domain r n) :
    bothFee r n (Rapid.reduction R.q r) (Rapid.product R.q (Dummy.size r n) r) (R.fee r n)
      ≤ budget R.allFee (R.degree+14) n r := by
  exact (both_bound r n _ _ _ _ _).trans ((Nat.mul_le_mul_left 8 (R.delivery h)).trans_eq
    (by unfold budget allFee; ring))

def attemptProgram (K : Type) [Field K] [DecidableEq K] (h : Domain r n)
    (B : Book r (Dummy.size r n) (width R.N n) (loss R.N r n) (budget R.initial R.degree n r))
    (hd : d.Prime) :=
  let E := Gauss.fast (K:=K) (a:=2) (d:=1) R.q (by decide) h.pos le_rfl le_rfl
  let X := MM.wide (K:=K) R.q h.pos (Dummy.size_ge r n)
  cutoff (bothGoals E X B R.q h.pos hd) (multiplier d)

set_option synthInstance.maxSize 1024 in
theorem thickSolver (h : Domain r n)
    (B : Book r (Dummy.size r n) (width R.N n) (loss R.N r n) (budget R.initial R.degree n r))
    (hd : d.Prime) (hlt : width R.N n < d) (hh : d ≤ 2*width R.N n) :
    Implements (Twin.code (R.attemptProgram ℚ h B hd)) r n (budget R.coefficient R.exponent n r)
      (budget R.coefficient R.exponent n r+96000*n*r^3) := by
  have hl : 0 < width R.N n := Nat.mul_pos (by decide : 0 < 200) (Nat.succ_pos _)
  let E := fun o : Twin.World =>
    Gauss.fast (K:=o.El) (a:=2) (d:=1) R.q (by decide) h.pos le_rfl le_rfl
  let X := fun o : Twin.World =>
    MM.wide (K:=o.El) R.q h.pos (Dummy.size_ge r n)
  let P := fun o : Twin.World => bothGoals (E o) (X o) B R.q h.pos hd
  apply realize (fun o => bundle (cutoff (P o) (multiplier d))) (by
    unfold P E X; together [])
  intro K _ _ x
  let _ := (byRadix (K:=K) B).tape.space
  let _ := (byMix (K:=K) B).tape.space
  let _ := (rollTrial (K:=K) B R.q hd.pos).tape.space
  let o := Twin.world K
  have hf : LV.Fast (P o) x (budget R.allFee (R.degree+14) n r) :=
    fun w => (both_fast (E o) (X o) B R.q h.pos hd hh x w).trans (R.oneBound h)
  have hm : 0 < multiplier d := by have := hd.pos; unfold multiplier; positivity
  have hs := both_success (E o) (X o) B R.q h.pos hd hl hlt hh (half h R.N) x
  have he := cutoff_exact h.len h.pos (both_safe (E o) (X o) B R.q h.pos hd x) hf hm hs
  have ha : overhead (rounds (multiplier d) r) (budget R.allFee (R.degree+14) n r)+24000*n*r ≤
      budget R.coefficient R.exponent n r :=
    repeated h.len h.pos (R.multipliers h hh) (le_refl (budget R.allFee (R.degree+14) n r))
  exact (Checked.of_run he).weaken (by omega) (by omega)

end Resources
end WLMI.Epilogue
end
