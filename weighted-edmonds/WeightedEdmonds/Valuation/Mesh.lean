import WeightedEdmonds.Valuation.Criteria

/-!
# Comparing arbitrary charts using an optimal reference frame

The test matrix on the second chart need not be obtained from the first
by specialization. This is useful in the minimal-carrier argument.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module
variable {K Γ U V I J : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ}

theorem norm_smul (u : Valuation K Γ) (c : K) (p : MvPolynomial U K) :
    norm u (c • p) = u c * norm u p := by
  rw [smul_eq_C_mul,norm_C_mul]

theorem norm_sum_le (u : Valuation K Γ) (F : J → MvPolynomial U K)
    (S : Finset J) {z : Γ} (h : ∀ i, norm u (F i) ≤ z) : norm u (∑ i ∈ S, F i) ≤ z := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,norm_zero]; exact zero_le'
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add u _ _).trans (max_le (h i) ih)

variable [Fintype J] [DecidableEq J] {L : Submodule K (MvPolynomial I K)}
    (b : Basis J K L) (Y : I → MvPolynomial U K) (e : J → U ⊕ I →₀ ℕ)
    (Z : I → MvPolynomial V K) {s : K}

def Prefer (u : Valuation K Γ) (L : Submodule K (MvPolynomial I K))
    (Y : I → MvPolynomial U K) (Z : I → MvPolynomial V K) (s : K) : Prop :=
  ∀ f ∈ L, norm u (aeval (noisy Z s) f) ≤ norm u (aeval (noisy Y s) f)

theorem prefer_iff (hs : s ≠ 0) (h : Wins u b Y s e) :
    Prefer u L Y Z s ↔ ∀ i, norm u (aeval (noisy Z s) (frame b Y e s i).val) ≤ 1 := by
  constructor
  · intro he i
    exact (he _ (frame b Y e s i).property).trans_eq (frame_unit b Y e hs h i)
  · intro he f hf
    let g := (⟨f,hf⟩ : L)
    have hh := congrArg L.subtype (frame_expand b Y e (Wins.ne_zero b Y e hs h) g)
    change norm u (aeval (noisy Z s) (L.subtype g)) ≤ _
    rw [hh,map_sum,map_sum]
    apply norm_sum_le
    intro i
    rw [map_smul,map_smul,norm_smul]
    exact (mul_le_mul_of_nonneg_left (he i) zero_le').trans
      ((mul_one _).le.trans (coeff_le u _ _))

theorem row_scale_iff (hs : s ≠ 0)
    (he : (minor Y 1 (L.subtype ∘ b) e).det ≠ 0) (i : J) :
    norm u (aeval (noisy Z s) (frame b Y e s i).val) ≤ 1 ↔
      norm u (aeval (noisy Z s) (frame b Y e 1 i).val) ≤ u s ^ amount flag (e i) := by
  rw [frame_scale b Y e hs he,Submodule.coe_smul_of_tower,map_smul,norm_smul,
    u.map_inv,u.map_pow,inv_mul_le_iff₀ (pow_pos (u.pos_iff.mpr hs) _),mul_one]

theorem prefer_fixed (hs : s ≠ 0) (h : Wins u b Y s e) :
    Prefer u L Y Z s ↔ ∀ i,
      norm u (aeval (noisy Z s) (frame b Y e 1 i).val) ≤ u s ^ amount flag (e i) := by
  have he := Wins.ne_zero b Y e hs h
  rw [minor_scale Y s] at he
  rw [prefer_iff b Y e Z hs h]
  exact forall_congr' (row_scale_iff b Y e Z hs (left_ne_zero_of_mul he))

end Weighted.Gauss

end

/-!
# Coefficients over the starting subfield

The input tuple and test basis use the starting scalar field F. The
ambient field may also contain fractional powers for sampled scales. The
normalized frame at scale one still has coefficients in F.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Matrix Module

variable {K U I J : Type} [Field K] (F : Subfield K)

def Over (F : Subfield K) (p : MvPolynomial U K) : Prop :=
  ∃ q : MvPolynomial U F, MvPolynomial.map F.subtype q = p

namespace Over

variable {F} {p : MvPolynomial U K}

theorem coeff_mem (h : Over F p) (a) : coeff a p ∈ F := by
  obtain ⟨q,rfl⟩ := h
  rw [coeff_map]
  exact (coeff a q).property

theorem of_coeff (h : ∀ a, coeff a p ∈ F) : Over F p := by
  change p ∈ Set.range (MvPolynomial.map F.subtype)
  rw [mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨a,_,rfl⟩ := mem_coeffs_iff.mp hc
  exact ⟨⟨_,h a⟩,rfl⟩

theorem std_basis (S : Set (I →₀ ℕ)) (i : S) : Over F (std K S i).val :=
  ⟨monomial i.val 1,by rw [map_monomial,map_one,std_apply]⟩

theorem eval_noisy {Y : I → MvPolynomial U K} (hy : ∀ i, Over F (Y i))
    {f : MvPolynomial I K} (hf : Over F f) : Over F (aeval (noisy Y 1) f) := by
  obtain ⟨g,hg⟩ := hf
  choose Z hz using hy
  refine ⟨aeval (noisy Z 1) g,?_⟩
  rw [← hg]
  clear hg
  induction g using MvPolynomial.induction_on with
  | C a => rw [aeval_C,MvPolynomial.algebraMap_eq,map_C,map_C,aeval_C,MvPolynomial.algebraMap_eq]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul,aeval_X,map_X,aeval_X]
    simp [noisy,map_rename,hz]

variable [Fintype J] [DecidableEq J] {M : Matrix J J K}

theorem det_mem (h : ∀ i j, M i j ∈ F) : M.det ∈ F := by
  let N : Matrix J J F := Matrix.of fun i j ↦ ⟨_,h i j⟩
  suffices M.det = F.subtype N.det by rw [this]; exact N.det.property
  rw [F.subtype.map_det]
  rfl

theorem inv_mem (h : ∀ i j, M i j ∈ F) (hne : M.det ≠ 0) (i j) : M⁻¹ i j ∈ F := by
  let N : Matrix J J F := Matrix.of fun i j ↦ ⟨_,h i j⟩
  have he : M = F.subtype.mapMatrix N := rfl
  have ho : N.det ≠ 0 := by
    intro hz
    rw [he,← F.subtype.map_det,hz,map_zero] at hne
    exact hne rfl
  have hi : M⁻¹ = F.subtype.mapMatrix (N⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [he,← map_mul,Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr ho),map_one]
  rw [hi]
  exact (N⁻¹ i j).property

variable {L : Submodule K (MvPolynomial I K)}
    {b : Basis J K L} {Y : I → MvPolynomial U K} (e : J → U ⊕ I →₀ ℕ)
    (hb : ∀ i, Over F (b i).val) (hy : ∀ i, Over F (Y i))

include hb hy

omit [Fintype J] [DecidableEq J] in
theorem minor_entries (i j : J) : minor Y 1 (L.subtype ∘ b) e i j ∈ F :=
  (eval_noisy hy (hb i)).coeff_mem (e j)

theorem minor_mem : (minor Y 1 (L.subtype ∘ b) e).det ∈ F :=
  det_mem (minor_entries e hb hy)

theorem frame_mem (he : (minor Y 1 (L.subtype ∘ b) e).det ≠ 0) (i : J) :
    Over F (frame b Y e 1 i).val := by
  apply of_coeff
  intro a
  rw [frame,testRow,Submodule.coe_sum,coeff_sum]
  apply Subfield.sum_mem
  intro j _
  rw [Submodule.coe_smul_of_tower,coeff_smul,smul_eq_mul]
  exact F.mul_mem (inv_mem (minor_entries e hb hy) he _ _) ((hb j).coeff_mem a)

end Over
end Weighted.Gauss

end

/-!
# Comparing at one sample of an interval

If no two admissible affine valuation lines change order between s and t,
every winning minor at s still wins at t. One-sided dominance across any
pair of charts is carried along, even if they are not nested.
-/

noncomputable section
namespace Weighted.Gauss
open MvPolynomial Matrix Module

variable {K Γ U V I J : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {F : Subfield K} {H B : ℕ} {s t : K}

def Safe (u : Valuation K Γ) (F : Subfield K) (H : ℕ) (s t : K) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∀ i ≤ H, ∀ j ≤ H,
    u x * u s ^ i ≤ u y * u s ^ j → u x * u t ^ i ≤ u y * u t ^ j

theorem bound_moves {Y : I → MvPolynomial U K} (hy : ∀ i, Over F (Y i))
    {f : MvPolynomial I K} (hf : Over F f) (hdeg : f.totalDegree ≤ H)
    {j : ℕ} (hj : j ≤ H) (hi : Safe u F H s t)
    (h : norm u (aeval (noisy Y s) f) ≤ u s ^ j) :
    norm u (aeval (noisy Y t) f) ≤ u t ^ j := by
  rw [norm_le_iff] at h ⊢
  intro a
  have hh := h a
  rw [noisy_coeff Y s,u.map_mul,u.map_pow] at hh
  rw [noisy_coeff Y t,u.map_mul,u.map_pow]
  by_cases hz : coeff a (aeval (noisy Y 1) f) = 0
  · rw [hz,u.map_zero,zero_mul]
    exact zero_le'
  have hle := (Limited.noisy Y 1 f a hz).trans hdeg
  simpa only [u.map_one,one_mul] using hi _ ((hf.eval_noisy hy).coeff_mem a)
    1 F.one_mem _ hle j hj (by rw [u.map_one,one_mul]; exact hh)

variable [Fintype J] [DecidableEq J] {L : Submodule K (MvPolynomial I K)}
    {b : Basis J K L} {Y : I → MvPolynomial U K} {Z : I → MvPolynomial V K}
    {e : J → U ⊕ I →₀ ℕ}

theorem Wins.base (h : Wins u b Y s e) (hs : s ≠ 0) :
    (minor Y 1 (L.subtype ∘ b) e).det ≠ 0 := by
  have h₀ := h.ne_zero b Y e hs
  rw [minor_scale Y s] at h₀
  exact left_ne_zero_of_mul h₀

theorem Wins.moves (h : Wins u b Y s e) (hs : s ≠ 0) (ht : t ≠ 0)
    (hb : ∀ i, Over F (b i).val) (hy : ∀ i, Over F (Y i))
    (hH : (∑ j, (b j).val.totalDegree) ≤ H) (hi : Safe u F H s t) : Wins u b Y t e := by
  obtain ⟨e',he',hm⟩ := attain_minor u b Y ht
  have hv := minor_le u b Y s e'
  rw [h,minor_scale Y s _ e',minor_scale Y s _ e,u.map_mul,u.map_mul,u.map_pow,u.map_pow] at hv
  apply le_antisymm _ (minor_le u b Y t e)
  rw [hm,minor_scale Y t _ e',minor_scale Y t _ e,u.map_mul,u.map_mul,u.map_pow,u.map_pow]
  exact hi _ (Over.minor_mem e' hb hy) _ (Over.minor_mem e hb hy) _
    ((slope_le Y t _ _ he').trans hH) _ ((slope_le Y 1 _ _ (h.base hs)).trans hH) hv

theorem prefer_moves {b : Basis J K (restrictTotalDegree I K B)}
    (h : Wins u b Y s e) (hs : s ≠ 0) (ht : t ≠ 0)
    (hb : ∀ i, Over F (b i).val) (hy : ∀ i, Over F (Y i)) (hz : ∀ i, Over F (Z i))
    (hH : (∑ j, (b j).val.totalDegree) ≤ H) (hB : B ≤ H) (hi : Safe u F H s t)
    (hp : Prefer u (restrictTotalDegree I K B) Y Z s) :
    Prefer u (restrictTotalDegree I K B) Y Z t := by
  have ht' := h.moves hs ht hb hy hH hi
  rw [prefer_fixed b Y e Z hs h] at hp
  rw [prefer_fixed b Y e Z ht ht']
  intro i
  have hle : amount flag (e i) ≤ H :=
    (Finset.single_le_sum (f := fun j ↦ amount flag (e j))
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        ((slope_le Y 1 _ _ (h.base hs)).trans hH)
  have hdeg := (mem_restrictTotalDegree _ _ _).mp (frame b Y e 1 i).property
  exact bound_moves hz (Over.frame_mem e hb hy (h.base hs) i) (hdeg.trans hB) hle hi (hp i)

end Weighted.Gauss

end

/-!
# An explicit single-denominator partition for integer-exponent lifts

Take D divisible by all positive integers through H, e.g. D = H!.
For an element of value ρ, the original coefficients have values in
ρ^(2D ℤ) or zero. On the grid of half-steps, 2q+1 is the sample between
2q and 2q+2. Comparing the lines at the sample implies both endpoint
comparisons. This uses no density or completeness assumption.
-/

noncomputable section
namespace Weighted.Gauss.Mesh

variable {D H i j : ℕ} {x y q r : ℤ}

/-- In the sign of the difference of the affine lines with a positive
slope difference k, divide by k. The nearest possible crossing is at
an even mesh coordinate. -/
theorem diff_pos {k : ℕ} (hk : 0 < k) (hd : k ∣ D)
    (hr : 2*q ≤ r) (h : 0 ≤ 2*(D:ℤ)*x+(2*q+1)*k) :
    0 ≤ 2*(D:ℤ)*x+r*k := by
  obtain ⟨c,rfl⟩ := hd
  have he (t : ℤ) :
      2*((↑(k*c) : ℤ))*x + t*k = (2*(c*x+q)+(t-2*q)) * k := by
    rw [Nat.cast_mul]
    ring
  rw [he] at h ⊢
  have hpos : 0 < (k:ℤ) := by omega
  have hh := nonneg_of_mul_nonneg_left h hpos
  exact mul_nonneg (by omega) hpos.le

theorem diff_neg {k : ℕ} (hk : 0 < k) (hd : k ∣ D)
    (hr : r ≤ 2*q+2) (h : 0 ≤ 2*(D:ℤ)*x-(2*q+1)*k) :
    0 ≤ 2*(D:ℤ)*x-r*k := by
  obtain ⟨c,rfl⟩ := hd
  have he (t : ℤ) :
      2*((↑(k*c) : ℤ))*x - t*k = (2*(c*x-q)-(t-2*q)) * k := by
    rw [Nat.cast_mul]
    ring
  rw [he] at h ⊢
  have hpos : 0 < (k:ℤ) := by omega
  have hh := nonneg_of_mul_nonneg_left h hpos
  exact mul_nonneg (by omega) hpos.le

theorem affine (hd : ∀ k, 0 < k → k ≤ H → k ∣ D)
    (hi : i ≤ H) (hj : j ≤ H) (hr : 2*q ≤ r) (hr' : r ≤ 2*q+2)
    (h : 2*(D:ℤ)*x + (2*q+1)*i ≤ 2*D*y + (2*q+1)*j) :
    2*(D:ℤ)*x + r*i ≤ 2*D*y + r*j := by
  rcases lt_trichotomy i j with hlt|he|hgt
  · have hh : 0 ≤ 2*(D:ℤ)*(y-x)+(2*q+1)*↑(j-i) := by
      rw [Nat.cast_sub hlt.le,mul_sub,mul_sub]
      omega
    have hr'' := diff_pos (by omega) (hd (j-i) (by omega) (by omega)) hr hh
    rw [Nat.cast_sub hlt.le,mul_sub,mul_sub] at hr''
    omega
  · subst j
    omega
  · have hh : 0 ≤ 2*(D:ℤ)*(y-x)-(2*q+1)*↑(i-j) := by
      rw [Nat.cast_sub hgt.le,mul_sub,mul_sub]
      omega
    have hr'' := diff_neg (by omega) (hd (i-j) (by omega) (by omega)) hr' hh
    rw [Nat.cast_sub hgt.le,mul_sub,mul_sub] at hr''
    omega

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {F : Subfield K} {ρ : Γ} {s t : K}

theorem line (hp : 0 < ρ) (D : ℕ) (x q : ℤ) (i : ℕ) :
    ρ ^ (2*(D:ℤ)*x) * (ρ^q)^i = ρ^(2*(D:ℤ)*x+q*i) := by
  rw [zpow_add₀ hp.ne',zpow_mul ρ q (i:ℤ),zpow_natCast]

def Discrete (u : Valuation K Γ) (F : Subfield K) (D : ℕ) (ρ : Γ) : Prop :=
  ∀ x ∈ F, x ≠ 0 → ∃ a : ℤ, u x = ρ ^ (2*(D:ℤ)*a)

theorem safe (hd : ∀ k, 0 < k → k ≤ H → k ∣ D)
    (hf : Discrete u F D ρ) (hp : 0 < ρ) (hl : ρ < 1)
    (hs : u s = ρ ^ (2*q+1)) (ht : u t = ρ ^ r) (hr : 2*q ≤ r) (hr' : r ≤ 2*q+2) :
    Safe u F H s t := by
  intro a ha b hb i hi j hj h
  by_cases hz : a = 0
  · rw [hz,u.map_zero,zero_mul]; exact zero_le'
  have hb' : b ≠ 0 := by
    intro he
    rw [he,u.map_zero,zero_mul,hs] at h
    exact (mul_pos (u.pos_iff.mpr hz) (pow_pos (zpow_pos hp _) _)).not_ge h
  obtain ⟨x,hx⟩ := hf a ha hz
  obtain ⟨y,hy⟩ := hf b hb hb'
  rw [hx,hy,hs,line hp,line hp,zpow_le_zpow_iff_right_of_lt_one₀ hp hl] at h
  rw [hx,hy,ht,line hp,line hp,zpow_le_zpow_iff_right_of_lt_one₀ hp hl]
  exact affine hd hj hi hr hr' h

theorem factorial_safe (hf : Discrete u F H.factorial ρ) (hp : 0 < ρ) (hl : ρ < 1)
    (hs : u s = ρ ^ (2*q+1)) (ht : u t = ρ ^ r) (hr : 2*q ≤ r) (hr' : r ≤ 2*q+2) :
    Safe u F H s t :=
  safe (fun _ hk hH ↦ Nat.dvd_factorial hk hH) hf hp hl hs ht hr hr'

theorem middle {a : K} (hp : 0 < ρ)
    (ha : u a = ρ ^ (2*q)) (hs : u s = ρ ^ (2*q+1)) (ht : u t = ρ ^ (2*q+2)) :
    u s ^ 2 = u a * u t := by
  rw [ha,hs,ht,pow_two,← zpow_add₀ hp.ne',← zpow_add₀ hp.ne']
  congr 1
  omega
end Weighted.Gauss.Mesh

end

/-!
# Equal slopes in the interior of a precision interval

An entry normalized at the sample can survive in the residue only on
the noise degree of its pivot. The same argument works for the row
evaluated on another chart that satisfies the endpoint bounds.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module
variable {K Γ k U V I J : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {a s t : K}

theorem equal_slope {A S T C : Γ} {i j : ℕ} (ht : 0 < T) (hts : T < S) (hsa : S < A)
    (hl : C * A ^ i ≤ A ^ j) (hm : C * S ^ i = S ^ j) (hr : C * T ^ i ≤ T ^ j) :
    i = j := by
  have hs := ht.trans hts
  have ha := hs.trans hsa
  rcases lt_trichotomy i j with hij|e|hji
  · have hle : j = (j-i)+i := (Nat.sub_add_cancel hij.le).symm
    rw [hle,pow_add] at hm hr
    have he := mul_right_cancel₀ (pow_pos hs _).ne' hm
    have hh := (mul_le_mul_iff_of_pos_right (pow_pos ht _)).mp hr
    rw [he] at hh
    exact ((pow_lt_pow_left₀ hts ht.le (Nat.sub_ne_zero_of_lt hij)).not_ge hh).elim
  · exact e
  · have hle : i = (i-j)+j := (Nat.sub_add_cancel hji.le).symm
    rw [hle,pow_add,← mul_assoc] at hm hl
    have hc : 0 < C := by
      by_contra! hz
      rw [le_antisymm hz zero_le',zero_mul,zero_mul] at hm
      exact (pow_pos hs _).ne hm
    have he : C * S ^ (i-j) = 1 := by
      apply mul_right_cancel₀ (pow_pos hs j).ne'
      rw [one_mul,hm]
    have hh : C * A ^ (i-j) ≤ 1 := by
      apply (mul_le_mul_iff_of_pos_right (pow_pos ha j)).mp
      rw [one_mul]
      exact hl
    have hx := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsa hs.le (Nat.sub_ne_zero_of_lt hji)) hc
    exact (hx.not_ge (hh.trans_eq he.symm)).elim

theorem entry_same (Z : I → MvPolynomial V K) (f : MvPolynomial I K)
    {j : ℕ} (ht : t ≠ 0) (hts : u t < u s) (hsa : u s < u a)
    (hl : norm u (aeval (noisy Z a) f) ≤ u a ^ j)
    (hr : norm u (aeval (noisy Z t) f) ≤ u t ^ j)
    (d : V ⊕ I →₀ ℕ)
    (he : u (coeff d (aeval (noisy Z s) f)) = u s ^ j) :
    amount flag d = j := by
  have hl' := (norm_le_iff u).mp hl d
  have hr' := (norm_le_iff u).mp hr d
  rw [noisy_coeff Z s,u.map_mul,u.map_pow] at he
  rw [noisy_coeff Z a,u.map_mul,u.map_pow] at hl'
  rw [noisy_coeff Z t,u.map_mul,u.map_pow] at hr'
  exact equal_slope (u.pos_iff.mpr ht) hts hsa hl' he hr'

/-- A nonzero coefficient of the reduced test has unit valuation. -/
theorem Data.coeff_unit (r : Data u k) (η : I → MvPolynomial U K)
    (p : (r.test η).integer) (d : U →₀ ℕ) :
    coeff d (r.residue η p) ≠ 0 ↔ u (coeff d (aeval η p.val)) = 1 := by
  rw [← r.form_spec,residue,RingHom.comp_apply,coeff_map,r.unit,inc,coeff_map]
  rfl

variable [Fintype J] [DecidableEq J] {L : Submodule K (MvPolynomial I K)}
    {b : Basis J K L} {Y : I → MvPolynomial U K} {Z : I → MvPolynomial V K}
    {e : J → U ⊕ I →₀ ℕ}

theorem frame_degree (ht : t ≠ 0) (hts : u t < u s) (hsa : u s < u a)
    (wa : Wins u b Y a e) (wt : Wins u b Y t e)
    (pa : Prefer u L Y Z a) (pt : Prefer u L Y Z t) (i : J)
    (d : V ⊕ I →₀ ℕ)
    (hu : u (coeff d (aeval (noisy Z s) (frame b Y e s i).val)) = 1) :
    amount flag d = amount flag (e i) := by
  have hs := (u.pos_iff.mpr ht).trans hts
  have ha := u.pos_iff.mp (hs.trans hsa)
  have hl := (prefer_fixed b Y e Z ha wa).mp pa i
  have hr := (prefer_fixed b Y e Z ht wt).mp pt i
  rw [frame_scale b Y e (u.pos_iff.mp hs) (wt.base ht),Submodule.coe_smul_of_tower,
    map_smul,coeff_smul,smul_eq_mul,u.map_mul,u.map_inv,u.map_pow] at hu
  apply entry_same Z _ ht hts hsa hl hr d
  exact (inv_mul_eq_one₀ (pow_pos hs _).ne').mp hu |>.symm

end Weighted.Gauss

end

/-!
# Viewing the noise as the sole polynomial variables

Substitute the free coordinates of the chart into any extension E
and leave the noise variables formal. Total degree in these variables
is exactly the slope used in the comparison of coefficients.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Weighted.Hasse

variable {U I k E Ω : Type} [CommRing k] [CommRing E] [CommRing Ω]

def slice (φ : k →+* E) (y : U → E) :
    MvPolynomial (U ⊕ I) k →+* MvPolynomial I E :=
  eval₂Hom (C.comp φ) (Sum.elim (fun j ↦ C (y j)) X)

@[simp] theorem slice_C (φ : k →+* E) (y : U → E) (c : k) :
    slice (I := I) φ y (C c) = C (φ c) := eval₂Hom_C _ _ _

@[simp] theorem slice_left (φ : k →+* E) (y : U → E) (j : U) :
    slice (I := I) φ y (X (.inl j)) = C (y j) := eval₂Hom_X' _ _ _

@[simp] theorem slice_right (φ : k →+* E) (y : U → E) (i : I) :
    slice (I := I) φ y (X (.inr i)) = X i := eval₂Hom_X' _ _ _

theorem slice_eval (φ : k →+* E) (y : U → E) (ψ : E →+* Ω) (x : I → Ω)
    (p : MvPolynomial (U ⊕ I) k) :
    eval₂Hom ψ x (slice φ y p) =
    eval₂Hom (ψ.comp φ) (Sum.elim (ψ ∘ y) x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [slice_C,eval₂Hom_C,eval₂Hom_C]; rfl
  | add _ _ h g => rw [map_add,map_add,h,g,map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul]
    cases i <;> simp [eval₂Hom_X']

def Pure (p : MvPolynomial (U ⊕ I) k) (j : ℕ) : Prop :=
  ∀ d, coeff d p ≠ 0 → amount flag d = j

theorem Pure.hom {p : MvPolynomial (U ⊕ I) k} {j : ℕ} (h : Pure p j)
    (φ : k →+* E) (y : U → E) : (slice φ y p).IsHomogeneous j := by
  rw [as_sum p,map_sum]
  apply IsHomogeneous.sum
  intro d hd
  rw [slice,eval₂Hom_monomial,RingHom.comp_apply,← h d (mem_support_iff.mp hd)]
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.prod _ _ (fun i ↦ flag i * d i)
  intro i _
  apply IsHomogeneous.pow
  cases i with
  | inl u => exact isHomogeneous_C _ _
  | inr i => exact isHomogeneous_X _ _

/-- Translate the noise variables by fresh formal variables, keeping
the free chart variables unchanged. -/
def shift : MvPolynomial (U ⊕ I) k →+* MvPolynomial I (MvPolynomial (U ⊕ I) k) :=
  eval₂Hom (C.comp C) (Sum.elim (fun j ↦ C (X (.inl j))) (fun i ↦ C (X (.inr i)) + X i))

@[simp] theorem shift_C (c : k) :
    shift (I := I) (U := U) (C c) = C (C c) := eval₂Hom_C _ _ _

@[simp] theorem shift_left (j : U) :
    shift (I := I) (k := k) (X (.inl j)) = C (X (.inl j)) := eval₂Hom_X' _ _ _

@[simp] theorem shift_right (i : I) :
    shift (U := U) (k := k) (X (.inr i)) = C (X (.inr i)) + X i := eval₂Hom_X' _ _ _

theorem shift_map (φ : k →+* E) (p : MvPolynomial (U ⊕ I) k) :
    shift (map φ p) = map (map φ) (shift p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul]
    cases i <;> simp

theorem shift_slice {L : Type} [Field L] (φ : k →+* L) (y : U → L)
    (p : MvPolynomial (U ⊕ I) k) :
    expand (slice φ y p) = map (slice φ y) (shift p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [expand]
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul]
    cases i <;> simp [expand]

end Weighted.Gauss

end

/-!
# The exact derivative of a reduced test

Expanding the noise by a fresh variable over the residue field
agrees coefficientwise with reducing an actual scaled Hasse
derivative of the scalar test. This also holds at ramified scales.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Weighted.Hasse WeightedCube.Jet

variable {U I k K Γ E : Type} [Field k] [Field K] [Field E]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}

theorem shift_rename (p : MvPolynomial U K) :
    shift (I := I) (rename Sum.inl p) = C (rename Sum.inl p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ h g => rw [map_add,map_add,h,g,map_add]
  | mul_X _ j h => rw [map_mul,map_mul,h,map_mul,rename_X,shift_left]

theorem shift_noisy (Y : I → MvPolynomial U K) (s : K) (p : MvPolynomial I K) :
    shift (aeval (noisy Y s) p) =
      map (aeval (noisy Y s)).toRingHom (taylor s p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [taylor]
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X _ j h =>
    rw [map_mul,map_mul,h,map_mul,map_mul]
    simp only [aeval_X,taylor,eval₂Hom_X',map_add,map_mul,map_C,map_X,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,MvPolynomial.algebraMap_eq,noisy,
      shift_rename,shift_C,shift_right,mul_add,add_assoc]

theorem taylor_degree (s : K) (p : MvPolynomial I K) (a : I →₀ ℕ) :
    (coeff a (taylor s p)).totalDegree ≤ p.totalDegree := by
  by_cases he : coeff a (taylor s p) = 0
  · rw [he,totalDegree_zero]; exact Nat.zero_le _
  · exact (Nat.le_add_left _ _).trans (taylor_joint s p a he)

namespace Data

variable (r : Data u k) (Y : I → MvPolynomial U K) (s : K)

theorem derivative_bound (p : (r.test (noisy Y s)).integer) (a : I →₀ ℕ) :
    norm u (aeval (noisy Y s) (coeff a (taylor s p.val))) ≤ 1 := by
  rw [← u.map_one]
  exact (levels Y (s := s) le_rfl p.val 1).mp
    ((show norm u (aeval (noisy Y s) p.val) ≤ 1 from p.property).trans_eq u.map_one.symm) a

def derivative (p : (r.test (noisy Y s)).integer) (a : I →₀ ℕ) :
    (r.test (noisy Y s)).integer :=
  ⟨coeff a (taylor s p.val), r.derivative_bound Y s p a⟩

theorem derivative_lift (p : (r.test (noisy Y s)).integer) (a : I →₀ ℕ) :
    inc u _ (coeff a (shift (r.form (noisy Y s) p))) =
      aeval (noisy Y s) (r.derivative Y s p a).val := by
  rw [← coeff_map]
  have he : shift (inc u _ (r.form (noisy Y s) p)) = map (inc u _) (shift (r.form (noisy Y s) p)) :=
    shift_map _ _
  rw [← he,form_spec,shift_noisy,coeff_map]
  rfl

theorem derivative_residue (p : (r.test (noisy Y s)).integer) (a : I →₀ ℕ) :
    coeff a (shift (r.residue (noisy Y s) p)) =
    r.residue (noisy Y s) (r.derivative Y s p a) := by
  rw [r.residue_spec _ _ _ (r.derivative_lift Y s p a),residue,RingHom.comp_apply,
    shift_map,coeff_map]

theorem derivative_slice (φ : k →+* E) (y : U → E) (p : (r.test (noisy Y s)).integer)
    (a : I →₀ ℕ) :
    coeff a (expand (slice φ y (r.residue (noisy Y s) p))) =
      slice φ y (r.residue (noisy Y s) (r.derivative Y s p a)) := by
  rw [shift_slice,coeff_map,r.derivative_residue]

end Data
end Weighted.Gauss

end

/-!
# Reduction in a minimizing frame

Compute an integral test on any chart which is dominated by the
reference chart. Expansion in the optimal reference frame works over
the valuation ring and therefore survives coefficient reduction.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module

variable {K Γ k U V I J E : Type} [Field K] [Field k] [Field E]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ} {a s t : K}
    {L : Submodule K (MvPolynomial I K)}
    {Y : I → MvPolynomial U K} {Z : I → MvPolynomial V K}

theorem prefer_refl (u : Valuation K Γ) (L : Submodule K (MvPolynomial I K))
    (Y : I → MvPolynomial U K) (s : K) : Prefer u L Y Y s := fun _ _ ↦ le_rfl

namespace Data

variable (r : Data u k)

def scalarTest (η : I → MvPolynomial U K) (x : u.integer) : (r.test η).integer :=
  ⟨C x.val, show r.test η (C x.val) ≤ 1 from (r.test_C η _).le.trans x.property⟩

variable [Fintype J] [DecidableEq J] {b : Basis J K L} {e : J → U ⊕ I →₀ ℕ}

def row (hs : s ≠ 0) (h : Wins u b Y s e) (hz : Prefer u L Y Z s) (i : J) :
    (r.test (noisy Z s)).integer :=
  ⟨(frame b Y e s i).val, (prefer_iff b Y e Z hs h).mp hz i⟩

theorem row_pure (ht : t ≠ 0) (hts : u t < u s) (hsa : u s < u a)
    (wa : Wins u b Y a e) (wt : Wins u b Y t e)
    (pa : Prefer u L Y Z a) (pt : Prefer u L Y Z t)
    (hs : s ≠ 0) (h : Wins u b Y s e) (hz : Prefer u L Y Z s) (i : J) :
    Pure (r.residue (noisy Z s) (r.row hs h hz i)) (amount flag (e i)) := by
  intro d hd
  exact frame_degree ht hts hsa wa wt pa pt i d ((r.coeff_unit (noisy Z s) (r.row hs h hz i) d).mp hd)

theorem row_expand (hs : s ≠ 0) (h : Wins u b Y s e)
    (hz : Prefer u L Y Z s) (hy : Prefer u L Z Y s)
    (p : (r.test (noisy Z s)).integer) (hp : p.val ∈ L) :
    ∃ c : J → k, r.residue (noisy Z s) p =
      ∑ i, C (c i) * r.residue (noisy Z s) (r.row hs h hz i) := by
  let x : J → u.integer := fun i ↦ ⟨_,(coeff_le u _ (e i)).trans
    ((hy _ hp).trans (show norm u (aeval (noisy Z s) p.val) ≤ 1 from p.property))⟩
  have he : p = ∑ i, r.scalarTest (noisy Z s) (x i) * r.row hs h hz i := by
    apply (r.test (noisy Z s)).integer.subtype_injective
    rw [map_sum]
    have he := congrArg L.subtype (frame_expand b Y e (h.ne_zero b Y e hs) ⟨_,hp⟩)
    rw [map_sum] at he
    refine he.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul,smul_eq_C_mul]
    rfl
  refine ⟨r.red ∘ x,?_⟩
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,r.residue_C _ (x i) _ rfl]
  rfl

def rowPoly (φ : k →+* E) (y : V → E) (hs : s ≠ 0)
    (h : Wins u b Y s e) (hz : Prefer u L Y Z s) (i : J) : MvPolynomial I E :=
  slice φ y (r.residue (noisy Z s) (r.row hs h hz i))

theorem slice_expand (φ : k →+* E) (y : V → E)
    (hs : s ≠ 0) (h : Wins u b Y s e)
    (hz : Prefer u L Y Z s) (hy : Prefer u L Z Y s)
    (p : (r.test (noisy Z s)).integer) (hp : p.val ∈ L) :
    ∃ c : J → k, slice φ y (r.residue (noisy Z s) p) =
      ∑ i, C (φ (c i)) * r.rowPoly φ y hs h hz i := by
  obtain ⟨c,hc⟩ := r.row_expand hs h hz hy p hp
  refine ⟨c,?_⟩
  rw [hc,map_sum]
  simp only [map_mul,slice_C,rowPoly]

end Data
end Weighted.Gauss

end

/-!
# A homogeneous Hasse-closed family, directly from a noisy chart

The linear identities are over the small residue field k, even after
substituting the free chart variables in a larger field. This is
necessary when recovering the coefficient field of the family.
-/

noncomputable section
namespace Weighted.Hasse

open MvPolynomial Set

variable {U I J k E : Type} [Field k] [Field E] [Algebra k E] [Fintype J]

structure Rows (k : Type) [Field k] [Algebra k E] (p : J → MvPolynomial I E) : Prop where
  graded : Graded (Set.range p)
  deriv : ∀ i a, ∃ c : J → k, coeff a (expand (p i)) =
    ∑ l, C (algebraMap k E (c l)) * p l

variable {p : J → MvPolynomial I E}

theorem Rows.closed (h : Rows k p) : Closed (range p) := by
  rintro _ ⟨i,rfl⟩ a
  obtain ⟨c,hc⟩ := h.deriv i a
  rw [hc]
  let A := Algebra.adjoin E (range p)
  exact A.sum_mem fun j _ ↦ A.mul_mem (A.algebraMap_mem _) (Algebra.subset_adjoin (mem_range_self j))

theorem zero_expand (g : MvPolynomial I E) (a : I →₀ ℕ) :
    constantCoeff (coeff a (expand g)) = coeff a g := by
  have he : map constantCoeff (expand g) = g := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [expand]
    | add _ _ h f => rw [map_add,map_add,h,f]
    | mul_X _ i h => rw [map_mul,map_mul,h]; simp [expand]
  rw [← coeff_map,he]

theorem homogeneous_zero {g : MvPolynomial I E} (h : g.IsHomogeneous 0) :
    g = C (constantCoeff g) := by
  classical
  ext a
  rw [coeff_C]
  by_cases ha : 0 = a
  · subst a; simp [constantCoeff_eq]
  · rw [if_neg ha]
    exact h.coeff_eq_zero (mt (Finsupp.degree_eq_zero_iff a).mp (Ne.symm ha))

theorem Rows.constant (h : Rows k p) (i : J) (hi : constantCoeff (p i) ≠ 0) :
    p i = C (constantCoeff (p i)) := by
  obtain ⟨j,hj⟩ := h.graded _ (mem_range_self i)
  by_cases he : j = 0
  · subst j; exact homogeneous_zero hj
  · exact (hi (hj.coeff_eq_zero (by rw [map_zero]; exact Ne.symm he))).elim

def ground (k : Type) [Field k] [Algebra k E] (p : J → MvPolynomial I E) :
    IntermediateField k E :=
  IntermediateField.adjoin k (range (constantCoeff ∘ p))

omit [Fintype J] in
theorem ground_constant (k : Type) [Field k] [Algebra k E] (p : J → MvPolynomial I E) (i : J) :
    constantCoeff (p i) ∈ ground k p :=
  IntermediateField.subset_adjoin k _ (mem_range_self i)

theorem Rows.coeff_mem (h : Rows k p) (i : J) (a : I →₀ ℕ) :
    coeff a (p i) ∈ ground k p := by
  obtain ⟨c,hc⟩ := h.deriv i a
  rw [← zero_expand,hc,map_sum]
  apply (ground k p).sum_mem
  intro j _
  rw [map_mul,constantCoeff_C]
  exact (ground k p).mul_mem ((ground k p).algebraMap_mem _) (ground_constant k p j)

end Weighted.Hasse

namespace Weighted.Gauss.Data

open MvPolynomial Weighted.Hasse Module

variable {K Γ k U V I J E : Type} [Field K] [Field k] [Field E] [Algebra k E]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ} {a s t : K}
    {B : ℕ} [Fintype J] [DecidableEq J]
    {b : Basis J K (restrictTotalDegree I K B)} {e : J → U ⊕ I →₀ ℕ}
    {Y : I → MvPolynomial U K} {Z : I → MvPolynomial V K}

theorem rowPoly_rows (r : Data u k) (y : V → E)
    (ht : t ≠ 0) (hts : u t < u s) (hsa : u s < u a)
    (wa : Wins u b Y a e) (wt : Wins u b Y t e)
    (pa : Prefer u (restrictTotalDegree I K B) Y Z a)
    (pt : Prefer u (restrictTotalDegree I K B) Y Z t)
    (hs : s ≠ 0) (h : Wins u b Y s e)
    (hz : Prefer u (restrictTotalDegree I K B) Y Z s)
    (hy : Prefer u (restrictTotalDegree I K B) Z Y s) :
    Rows k (r.rowPoly (algebraMap k E) y hs h hz) where
  graded := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(r.row_pure ht hts hsa wa wt pa pt hs h hz i).hom _ _⟩
  deriv := by
    intro i d
    unfold rowPoly
    rw [derivative_slice]
    apply r.slice_expand _ _ hs h hz hy
    apply (mem_restrictTotalDegree _ _ _).mpr
    exact (taylor_degree s (frame b Y e s i).val d).trans
      ((mem_restrictTotalDegree _ _ _).mp (frame b Y e s i).property)

end Weighted.Gauss.Data

end
