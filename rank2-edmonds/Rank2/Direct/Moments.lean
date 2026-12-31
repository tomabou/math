import Rank2.Reach.Rows
import Rank2.Internal.Series

/-! Entry into a class. The first projected coefficient is itself a
silent row. This only uses the two-point transfer identity. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal

theorem swap_power (U V : Matrix T T K) (n : ℕ) : U * (V*U)^n = (U*V)^n * U := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← Matrix.mul_assoc,ih,pow_succ]; simp only [Matrix.mul_assoc]

theorem Silent.moment (h : Silent A B D) (x : Fin m → K) (n : ℕ) :
    A*(scales x * B)^n * scales x * D = 0 := by
  rw [Matrix.mul_assoc A,← swap_power]
  ext p q
  rw [← get_transfer]
  have he : getL A p * scales x * (B*scales x)^n * getR D q = 0 :=
    (h.entry p q).moment (RingHom.id K) x (by simp [Support.all]) n
  rw [Matrix.mul_assoc (getL _ _) (scales x)] at he
  rw [he]
  rfl

theorem Two.map (h : Two A B D s) (f : K →+* F) : Two (A.map f) (B.map f) (D.map f) s :=
  fun H _ g => h H (g.comp f)

theorem mixed_eq (hx : regular B (scales x)) (hy : regular B (scales y))
    (h : mixed A B D s x y = 0) (h₀ : A*mask s K*res B (scales y)*D = 0) :
    A * res B (scales x) *
      (B * mask s K * res B (scales y) * D - mask s K * inR B D y) = 0 := by
  rw [mixed,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc _ (scales y),to_inR hy,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (mask s K) (scales x),mask_commute,
    ← Matrix.mul_assoc _ (scales x),from_outL hx] at h
  conv at h => lhs; lhs; lhs; lhs; lhs; rw [outL,moveL]
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,h₀,zero_add] at h
  simpa only [Matrix.mul_sub,Matrix.mul_assoc] using h

theorem Two.offset (h : Two A B D s) (hy : regular B (scales y)) :
    Silent A B (B * mask s K * res B (scales y) * D - mask s K * inR B D y) := by
  let f := liftHom m K
  have he := resolves_map (of_regular hy) f
  rw [scales_map] at he
  have hc : (inR B D y).map f = inR (B.map f) (D.map f) (f ∘ y) := by
    simp only [inR,moveR,Matrix.map_add f (map_add f),Matrix.map_mul,he.res_eq]
  have hz := mixed_eq (good B) he.regular
    (h _ f (vars m K) (f ∘ y) (good B) he.regular)
    ((h.map f).left.onPoint he.regular)
  unfold Silent
  dsimp only
  change A.map f * res (B.map f) (scales (vars m K)) * (B * mask s K * res B (scales y) * D - mask s K * inR B D y).map f = 0
  rw [Matrix.map_sub _ (map_sub _),Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,
    mask_map,← he.res_eq,hc]
  exact hz


theorem Two.step (h : Two A B D s) (n : ℕ)
    (hz : A*(scales x*B)^n * mask s K * scales x = 0) :
    Silent (A*(scales x*B)^(n+1)*mask s K) B D := by
  let f := liftHom m K
  have ht := ((h.map f).offset (good B)).moment (f ∘ x) n
  have he := congrArg (fun S : Matrix I T K => S.map f) hz
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,Matrix.map_pow,Matrix.map_mul,
    mask_map,scales_map,Matrix.map_zero _ (map_zero _),Matrix.mul_assoc _ (mask _ _),
    mask_commute,← Matrix.mul_assoc] at he
  rw [Matrix.mul_sub,← Matrix.mul_assoc _ (mask s _),he,Matrix.zero_mul,sub_zero] at ht
  unfold Silent
  dsimp only
  rw [pow_succ,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,Matrix.map_pow,Matrix.map_mul,
    mask_map,scales_map]
  simp only [Matrix.mul_assoc] at ht ⊢
  exact ht

end Rank2.Reach
