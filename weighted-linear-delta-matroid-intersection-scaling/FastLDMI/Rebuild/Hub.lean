import FastLDMI.Rebuild.Normalize

/-!
# Choosing the quotient hub by a minimum-price nonzero coordinate

A full determinant term witnesses a tight position in every row.
Dividing that row by a minimum-price entry therefore gives a legal
hub operation. The remaining basis change respects both endpoints.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Field K] [Fintype V] [DecidableEq V]
  {i k : V} {q s : V → ℤ} {f : V → K} {M L : Matrix V V K}
  {l : ℤ}

def Pivots (q : V → ℤ) (v : V → K) (k : V) :=
  v k ≠ 0 ∧ ∀ j, v j ≠ 0 → q k ≤ q j

def divided (k : V) (v : V → K) := (v k)⁻¹ • v

omit [Fintype V] [DecidableEq V] in
theorem Pivots.ready {v : V → K} (p : Pivots q v k) : Ready q k (divided k v) := by
  refine ⟨inv_mul_cancel₀ p.1,fun j n => p.2 j ?_⟩
  exact fun z => n (by simp [divided,z])

omit [Fintype V] [DecidableEq V] in
theorem Pivots.scale {v : V → K} {c : K} (u : c ≠ 0) :
    Pivots q (c • v) k ↔ Pivots q v k := by simp [Pivots,u]

omit [Fintype V] [DecidableEq V] in
theorem divided_scale {v : V → K} {c : K} (u : c ≠ 0) :
    divided k (c • v) = divided k v := by
  simp only [divided,Pi.smul_apply,smul_eq_mul,_root_.mul_inv_rev,smul_smul]
  rw [mul_assoc,inv_mul_cancel₀ u,mul_one]

theorem pivots_exists [DecidableEq K] (q : V → ℤ) {v : V → K} (u : v ≠ 0) :
    ∃ k, Pivots q v k := by
  have n : (univ.filter (fun j => v j ≠ 0)).Nonempty := by
    by_contra h
    exact u (funext fun i => by by_contra z; exact h ⟨i,mem_filter.mpr ⟨mem_univ _,z⟩⟩)
  obtain ⟨k,y,m⟩ := exists_min_image _ q n
  exact ⟨k,(mem_filter.mp y).2,fun j x => m j (mem_filter.mpr ⟨mem_univ _,x⟩)⟩

namespace Compatible
variable (u : Compatible s q L)
include u

theorem tight_pos (i : V) : ∃ k, L i k ≠ 0 ∧ q k = s i := by
  obtain ⟨σ,h⟩ := full_term u.leading.unit.ne_zero
  obtain ⟨k,t⟩ := σ.surjective i
  have z := h k
  rw [t] at z
  have y := lead_weight z
  rw [lead_eq y] at z
  exact ⟨_,z,y.symm⟩

theorem price_at (x : Pivots q (L i) k) : q k = s i := by
  obtain ⟨j,y,v⟩ := u.tight_pos i
  exact le_antisymm ((x.2 _ y).trans v.le) (u.filt x.1)

theorem lift (w : 0 ≤ l) (e : ∀ j, j ≠ k → L i j = 0) (p : q k = s i) :
    Compatible (grow s i l) (grow q k l) L := by
  refine ⟨u.unit,?_,by rw [sum_grow,sum_grow,u.sum]⟩
  intro x y n
  by_cases r : x = i
  · subst x
    have j : y = k := by by_contra b; exact n (e _ b)
    subst y; simp [grow,p]
  have a := u.filt n
  rw [grow,grow,if_neg r]
  split <;> omega

end Compatible

theorem row_mul_unit {v : V → K} (n : v k ≠ 0) {L : Matrix V V K} (e : L i = v) :
    ∀ j, j ≠ k → (L * (fan k (divided k v))⁻¹) i j = 0 := by
  have z : L i = v k • fan k (divided k v) k := by
    rw [e,fan,updateRow_self,divided,smul_inv_smul₀ n]
  intro j d
  have u := fan_unit (show divided k v k = 1 from inv_mul_cancel₀ n)
  change L i ⬝ᵥ (fun a => (fan k (divided k v))⁻¹ a j) = _
  rw [z,smul_dotProduct]
  change v k • (fan k (divided k v) * (fan k (divided k v))⁻¹) k j = _
  rw [mul_nonsing_inv _ u,one_apply_ne (Ne.symm d),smul_zero]

theorem Compatible.fan_lift (u : Compatible s q L)
    (w : 0 ≤ l) (x : Pivots q (L i) k) :
    Compatible (grow s i l) (grow q k l) (L * (fan k (divided k (L i)))⁻¹) :=
  (u.mul x.ready.compatible.inv).lift w (row_mul_unit x.1 rfl) (u.price_at x)

end
end FastLDMI.Polar
