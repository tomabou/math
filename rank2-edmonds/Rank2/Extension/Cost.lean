import Rank2.Extension.Residues
import Rank2.Extension.Special
import Rank2.Integral

/-! All overheads of the simulation are polynomial in the logarithm
of the alphabet size, plus the time to load the data. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {w : ℕ} {k : Kernels I}
  {A B C : Wire}
open Matrix Code

variable {d m p h : ℕ}

def Available (C : ℕ) := ∀ h : ℕ, 0 < h → ∃ (k : Kernels (Fin h)) (w : ℕ),
  Ready k w ∧ w ≤ C*h^3

theorem available : ∃ C, Available C := by
  have hm : MM.Speed 1 1 1 3 := by
    convert MM.square (show 0 < (3/4:ℝ) by norm_num) using 1
    norm_num
  obtain ⟨a,u,hu,hu'⟩ := Elim.table hm
  obtain ⟨b,D,t,hD,ht,ht'⟩ := Elim.gauss_table (Elim.speed_of_square (by norm_num) hm)
  obtain ⟨d,hd⟩ := exists_nat_ge D
  refine ⟨2+13+d+a,?_⟩
  intro n hn
  have he := (Fintype.card_fin n).le
  obtain ⟨q,hq⟩ := hu n hn _ _ _ he he he
  obtain ⟨r,hr⟩ := ht n hn _ _ he he
  have hp : 0 < Fintype.card (Fin n) := by simpa using hn
  refine ⟨⟨q,r⟩,_,ready (k := ⟨q,r⟩) hp hq hr,?_⟩
  have ht₁ := (ht' n).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have hu₁ := hu' n
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht₁ hu₁
  have ht₂ : t n ≤ d*n^3 := by exact_mod_cast ht₁
  have hu₂ : u n ≤ a*n^3 := by exact_mod_cast hu₁
  have hh : 1 ≤ n^3 := one_le_pow₀ hn
  have hn₂ : n*n ≤ n^3 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right hn (by decide)
  rw [Fintype.card_fin,add_mul,add_mul,add_mul]
  omega

def factor (C d : ℕ) := 18*(C*logarithm d ^ 3)+6

theorem load_mono (h : ℕ) (hle : h ≤ logarithm d) : loadW m d h ≤ loadW m d (logarithm d) := by
  unfold loadW gridW cellW matCost
  gcongr

theorem branches {C : ℕ} (hc : Available C) (P : Procedure d m) :
    ∃ Q : Fin d → Procedure d m, ∀ i : Fin d, i.val.Prime →
      Branch i.val P (Q i) (loadW m d (logarithm d)) (factor C d) := by
  suffices ∀ i : Fin d, ∃ q : Procedure d m, i.val.Prime →
      Branch i.val P q (loadW m d (logarithm d)) (factor C d) by
    choose q hq using this
    exact ⟨q,hq⟩
  intro i
  by_cases hp : i.val.Prime
  · let _ : Fact i.val.Prime := ⟨hp⟩
    let h := Nat.log i.val d + 1
    have hl : h ≤ logarithm d := Nat.add_le_add_right
      (Nat.log_anti_left (by decide : 1 < 2) hp.two_le) _
    obtain ⟨k,w,hk,hw⟩ := hc h (Nat.succ_pos _)
    have hd : d ≤ i.val ^ h := (Nat.lt_pow_succ_log_self hp.one_lt d).le
    obtain ⟨q,hq⟩ := small hk (by omega) i.isLt.le hd P
    refine ⟨q,fun _ => hq.weak (load_mono _ hl) ?_⟩
    unfold factor
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))) _
  · exact ⟨P,fun he => (hp he).elim⟩

end Rank2.Extension
