import Rank2.Direct.Jet

/-! A row reachable at a regular point is already reached by a coefficient
of bounded order. The bound depends on the number of nonzero blocks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal
variable {v u a b : Line m → K} {e r : Line m}
variable {p q n k : ℕ}

open Module Submodule

def rays (B : Matrix T T K) (x : Fin m → K) (a : T → K) (n : ℕ) :=
  Submodule.span K {w | ∃ k : ℕ, k < n ∧ w = jet B x a (k+1)}

theorem rays_le (hn : n ≤ k) : rays B x a n ≤ rays B x a k := by
  apply span_mono
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,hj.trans_le hn,rfl⟩

theorem ray_mem (hk : k < n) : jet B x a (k+1) ∈ rays B x a n :=
  subset_span ⟨k,hk,rfl⟩

theorem rays_rank (B : Matrix T T K) (x : Fin m → K) (a : T → K) (n : ℕ) :
    finrank K (rays B x a n) ≤ (scales x).rank := by
  apply le_trans _ (Matrix.rank_mul_le_left (scales x) B)
  rw [rank_eq_finrank_span_row,← range_vecMulLinear]
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨jet B x a k,by rw [Matrix.vecMulLinear_apply,jet_next,vecMul_vecMul]⟩

theorem rays_stop (h : (scales x).rank ≤ p) (a : T → K) :
    ∃ k ≤ p, rays B x a k = rays B x a (k+1) := by
  by_contra! hn
  have he : ∀ k ≤ p+1, k ≤ finrank K (rays B x a k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hl : finrank K (rays B x a k) < finrank K (rays B x a (k+1)) :=
        lt_of_not_ge (fun h' => hn k (by omega)
          (Submodule.eq_of_le_of_finrank_le (rays_le (by omega)) h'))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt hl)
  exact Nat.not_succ_le_self _ ((he _ (le_refl _)).trans ((rays_rank B x a _).trans h))

def trail (B : Matrix T T K) (x : Fin m → K) (a : T → K) :=
  a ᵥ* res B (scales x) ᵥ* B

theorem trail_equation (h : regular B (scales x)) (a : T → K) :
    trail B x a ᵥ* (1 - scales x * B) = jet B x a 1 := by
  have eh : res B (scales x) * B * (1 - scales x * B) = scales x * B := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.sub_mul]
    exact congrArg (· * B) (sub_eq_of_eq_add (of_regular h).right.symm)
  rw [trail,vecMul_vecMul,vecMul_vecMul,← Matrix.mul_assoc,eh,jet,pow_one]

theorem trail_inj (h : regular B (scales x)) :
    Function.Injective (1 - scales x * B).vecMulLinear := by
  have he : (1 - scales x * B)*(1 + res B (scales x)*B) = 1 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,
      ← Matrix.add_mul,(of_regular h).left,add_sub_cancel_right]
  exact Matrix.vecMul_injective_iff_isUnit.mpr (isUnit_of_mul_isUnit_left (by rw [he]; exact isUnit_one :
    IsUnit ((1 - scales x * B)*(1 + res B (scales x)*B))))

theorem trail_mem (h : regular B (scales x)) (a : T → K) (hr : (scales x).rank ≤ p) :
    trail B x a ∈ rays B x a p := by
  obtain ⟨k,hk,he⟩ := rays_stop (B:=B) hr a
  let U := rays B x a k
  let f := (1 - scales x * B).vecMulLinear
  have hf : ∀ v ∈ U, f v ∈ U := by
    change rays B x a k ≤ U.comap f
    apply span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    change f (jet B x a (l+1)) ∈ U
    dsimp only [f]
    rw [Matrix.vecMulLinear_apply,vecMul_sub,vecMul_one]
    refine U.sub_mem (ray_mem hl) ?_
    rw [show U = rays B x a (k+1) from he,← vecMul_vecMul,← jet_next]
    exact ray_mem (Nat.succ_lt_succ hl)
  let g := f.restrict hf
  have hg : Function.Injective g := by
    intro u v he'
    exact Subtype.ext (trail_inj h (congrArg Subtype.val he'))
  have hmem : jet B x a 1 ∈ U := by
    rw [show U = rays B x a (k+1) from he]
    exact ray_mem (k:=0) (by omega)
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hg ⟨_,hmem⟩
  have hev : v.val = trail B x a :=
    trail_inj h ((congrArg Subtype.val hv).trans (trail_equation h a).symm)
  rw [← hev]
  exact rays_le hk v.property
end Rank2.Reach
