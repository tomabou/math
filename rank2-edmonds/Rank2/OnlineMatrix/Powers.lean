import Rank2.OnlineMatrix.Rate
import Rank2.UniformElim.Verified

/-! Fixed configurations shared by all integer scales in the large-gap
phase. The extra two powers pay for slack and the leading constant. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal
open MM
/-- The request is fixed before the first numerical input. Keep this
value shared even inside the closures of the variable-size controllers. -/
@[noinline] def block : UniformMM.Config := UniformMM.squareConfig 1 4096 (by decide) (by decide)
@[noinline] def short : UniformMM.Config := UniformMM.thinConfig 1 4096 (by decide) (by decide)

def Thin (q : ℕ) : Prop :=
  ∀ k j : ℕ, k ≤ 4096 → 2*j ≤ k →
    ∀ (I J S : Type) [Fintype I] [Fintype J] [Fintype S]
      [Address I] [Address J] [Address S],
    Fintype.card I ≤ q^k → Fintype.card J ≤ q^k → Fintype.card S ≤ q^j →
      Valid (product short (q^k) I J S) (q^(2*k+2)) (q^(k+1))

def Square (q : ℕ) : Prop :=
  ∀ k z : ℕ, k ≤ 4096 → 9*k ≤ 4*z →
    ∀ (I J S : Type) [Fintype I] [Fintype J] [Fintype S]
      [Address I] [Address J] [Address S],
    Fintype.card I ≤ q^k → Fintype.card J ≤ q^k → Fintype.card S ≤ q^k →
      Valid (product block (q^k) I J S) (q^(z+2)) (q^(k+1))

def Eliminate (q C : ℕ) : Prop :=
  ∀ k z : ℕ, k ≤ 4096 → 9*k ≤ 4*z →
    ∀ (I J : Type) [Fintype I] [Fintype J] [Address I] [Address J],
    Fintype.card I ≤ q^k → Fintype.card J ≤ q^k →
      Elim.Gauss (inverse block (q^k) I J) (q^(z+2)) (4*q^k) (C*(4*q^k))

private theorem side_half {q k j : ℕ} (hq : 1 ≤ q) (hj : 2*j ≤ k) :
    q^j ≤ side (q^k) (1/2) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  rw [Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hp (by
    have : (2:ℝ)*j ≤ k := by exact_mod_cast hj
    linarith)

private theorem lift {D a : ℝ} {q k z w : ℕ}
    (hq : 1 ≤ q) (hD : D ≤ q) (he : (k:ℝ)*a ≤ z+1)
    (hw : (w:ℝ) ≤ D*((q^k : ℕ):ℝ)^a) : w ≤ q^(z+2) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [show z+2 = z+1+1 from rfl,pow_succ',Nat.cast_mul,Nat.cast_pow]
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)] at hw
  refine hw.trans (mul_le_mul hD ?_ (by positivity) (by positivity))
  rw [← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
  exact Real.rpow_le_rpow_of_exponent_le hp he


theorem thin_family : ∃ Q, ∀ q ≥ Q, Thin q := by
  have hv : ∃ C, 0 < C ∧ UniformMM.Solves short C 1 1 (1/2) (2+1/4096) := by
    simpa only [short,Nat.cast_one,Nat.cast_ofNat] using
      UniformMM.thinConfig_ok (u:=1) (v:=4096) (by decide) (by decide)
  obtain ⟨C,hC,h⟩ := hv
  refine ⟨3*C+99,?_⟩
  intro q hq k j hk hj I J S _ _ _ _ _ _ hi hu hs
  have hp : 1 ≤ q := by omega
  obtain ⟨w,hm,hw⟩ := product_speed h (pow_pos hp _) (by norm_num) hi hu
    (hs.trans (side_half hp hj)) (hs.trans (Nat.pow_le_pow_right hp (by omega)))
  refine hm.weaken (lift hp (by exact_mod_cast hq) ?_ hw) ?_
  · have : (k:ℝ) ≤ 4096 := by exact_mod_cast hk
    push_cast; linarith
  · rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)

theorem block_ok : ∃ C, 0 < C ∧ UniformMM.Solves block C 1 1 1 (9/4+1/4096) := by
  simpa only [block,Nat.cast_one,Nat.cast_ofNat] using
    UniformMM.squareConfig_ok (u:=1) (v:=4096) (by decide) (by decide)

theorem square_family : ∃ Q, ∀ q ≥ Q, Square q := by
  obtain ⟨C,hC,h⟩ := block_ok
  refine ⟨3*C+99,?_⟩
  intro q hq k z hk hz I J S _ _ _ _ _ _ hi hu hs
  have hp : 1 ≤ q := by omega
  obtain ⟨w,hm,hw⟩ := product_speed h (pow_pos hp _) (by norm_num) hi hu
    (by rw [show side (q^k) 1 = q^k by simp only [side,Real.rpow_one,Nat.ceil_natCast]];exact hs) hs
  refine hm.weaken (lift hp (by exact_mod_cast hq) ?_ hw) ?_
  · have : (k:ℝ) ≤ 4096 := by exact_mod_cast hk
    have : (9:ℝ)*k ≤ 4*z := by exact_mod_cast hz
    linarith
  · rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)

theorem elimination_family : ∃ Q C, ∀ q ≥ Q, Eliminate q C := by
  obtain ⟨C,_,hm⟩ := block_ok
  obtain ⟨D,_,h⟩ := UniformElim.of_square (by norm_num) hm
  refine ⟨⌈3*D+99⌉₊+1,C,?_⟩
  intro q hq k z hk hz I J _ _ _ _ hi hj
  have hp : 1 ≤ q := by omega
  have hd : 3*D+99 ≤ q := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  obtain ⟨w,hg,hw⟩ := inverse_speed h (pow_pos hp _) (by norm_num) hi hj
  have he : (k:ℝ)*(9/4+1/4096) ≤ z+1 := by
    have : (k:ℝ) ≤ 4096 := by exact_mod_cast hk
    have : (9:ℝ)*k ≤ 4*z := by exact_mod_cast hz
    linarith
  intro K _ _ g b A ha
  obtain ⟨r,P,hr,hP⟩ := hg _ g b A ha
  exact ⟨r,P,hr.weaken (lift hp hd he hw) le_rfl,hP⟩

theorem families :
    ∃ Q C, ∀ q ≥ Q, Thin q ∧ Square q ∧ Eliminate q C := by
  obtain ⟨i,hi⟩ := thin_family
  obtain ⟨j,hj⟩ := square_family
  obtain ⟨k,C,hk⟩ := elimination_family
  exact ⟨i+j+k,C,fun _ h => ⟨hi _ (by omega),hj _ (by omega),hk _ (by omega)⟩⟩

end Rank2.Online.Ordinal

