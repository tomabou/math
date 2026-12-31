import Rank2.OnlineInner.Principal
import Rank2.Internal.SpinSpeed

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Polynomial
variable {m d k L c a b : ℕ} {A B : Wire}


noncomputable def pool (f : Family) (d m : ℕ) : Pool d m := fun k _ => f d k

theorem pool_rate {s : ℝ} {f : Family} (hp : PrincipalRate f s) (hs : 2 ≤ s) :
    ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
      ∀ d m, c*width m ^ 2 ≤ d → ∃ w,
        Library (pool f d m) w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s := by
  obtain ⟨c,D,P,hD,hp⟩ := hp
  refine ⟨c,D+1,P,by positivity,?_⟩
  intro d m hd
  let w := ⌈D*(width m:ℝ)^s⌉₊
  refine ⟨w,?_,?_⟩
  · intro k hk hn K _ _ g h z a C b hz h₂ ha hc hb hi
    have he := Nat.add_le_add_left hk 1
    obtain ⟨t,hq,ht⟩ := hp d k hn
      ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left he 2)).trans hd)
    have hw : t ≤ w := by
      apply Nat.cast_le (α := ℝ) |>.mp
      exact ht.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr he) (by linarith)) hD.le).trans
        (Nat.le_ceil _))
    exact (hq K g h z a C b hz h₂ ha hc hb hi).weaken hw le_rfl
  have hu : (1:ℝ) ≤ (width m:ℝ) := by exact_mod_cast Nat.le_add_right 1 m
  have he := Real.one_le_rpow hu (by linarith : 0 ≤ s)
  have hl : (w:ℝ) < D*(width m:ℝ)^s+1 := Nat.ceil_lt_add_one (by positivity)
  linarith

end Rank2.OnlineInner
