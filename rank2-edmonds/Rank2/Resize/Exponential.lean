import Rank2.Resize.GridCost

/-! An elementary bound on the polynomial factor in ternary search.
The comparison here is only a hypothesis of a complexity theorem.
The algorithm need not compute these real powers. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Resize
variable {s ε : ℝ}

theorem linear_geometric (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, (width d:ℝ) ≤ c * ((3:ℝ)^d)^δ := by
  let a := (3:ℝ)^δ - 1
  have ha : 0 < a := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hδ)
  let c := 1+a⁻¹
  have hc : 0 < c := by unfold c;positivity
  refine ⟨c,hc,fun d => ?_⟩
  have h := one_add_mul_le_pow (show -2 ≤ a by linarith) d
  rw [show 1+a=(3:ℝ)^δ by unfold a;ring,← Real.rpow_mul_natCast (by norm_num),
    mul_comm δ,Real.rpow_natCast_mul (by norm_num)] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h hc.le)
  unfold width c
  push_cast
  have hm := mul_nonneg (Nat.cast_nonneg d (α:=ℝ)) ha.le
  have he : a⁻¹ * ((d:ℝ) * a) = d := by field_simp
  rw [add_mul,one_mul,mul_add,he]
  linarith [inv_pos.mpr ha]

theorem search_geometric (hs : 0 < s) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, search s d ≤ c * ((3:ℝ)^d)^(1+ε/4) := by
  let δ := ε/4/s
  obtain ⟨c,hc,h⟩ := linear_geometric δ (by unfold δ;positivity)
  refine ⟨c^s,by positivity,fun d => ?_⟩
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) (h d) hs.le
  rw [Real.mul_rpow hc.le (by positivity),← Real.rpow_mul (by positivity),
    show δ*s = ε/4 by unfold δ;field_simp] at hh
  unfold search
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (3:ℝ)^d)).trans
  rw [Real.rpow_add (by positivity),Real.rpow_one]
  exact le_of_eq (by ring)


theorem search_at {d : ℕ} {x a c : ℝ} (hc : 0 < c) (hε : 0 < ε) (hx : 1 ≤ x) (ha : a ≤ 4)
    (hh : search s d ≤ c * ((3:ℝ)^d)^(1+ε/4)) (hd : (3:ℝ)^d ≤ x^a) :
    search s d ≤ c*x^(a+ε) := by
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  apply (Real.rpow_le_rpow (by positivity) hd (by positivity : 0 ≤ 1+ε/4)).trans
  rw [← Real.rpow_mul (by linarith : 0 ≤ x)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)

theorem front_power (hs : 1 ≤ s) (n p m : ℕ) :
    front s n p m ≤ 2*(extent n p m:ℝ)^s := by
  let N := extent n p m
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by unfold N extent;omega)
  have hm : (width m:ℝ) ≤ N := by
    exact_mod_cast (show width m ≤ N by unfold N extent width;omega)
  have hd : (width (RightBasis.size n p m):ℝ) ≤ N :=
    le_trans (Nat.cast_le.mpr (Nat.add_le_add_left (RightBasis.size_le ..) 1)) hm
  have hr : (N:ℝ)*(N:ℝ)^(s-1) = (N:ℝ)^s := by
    conv_lhs => lhs; rw [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hN,show 1+(s-1)=s by ring]
  have hu := mul_le_mul hm (Real.rpow_le_rpow (by positivity) hd (by linarith : 0 ≤ s-1))
    (by positivity) hN.le
  rw [hr] at hu
  rw [front,two_mul]
  exact add_le_add le_rfl hu

end Rank2.Resize

