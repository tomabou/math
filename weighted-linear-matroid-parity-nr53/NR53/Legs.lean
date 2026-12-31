import NR53.Planes
import NR53.Weak

/-! W.5. Within one pair, normalize a nonzero pivot to (1,0).
The uniform formula also handles a zero pair and dependent pairs. -/
set_option autoImplicit false
namespace NR53.Legs
open Matrix
variable {F : Type} [Field F] [DecidableEq F] {r p : ℕ}

def unit (a : F) : F := if a = 0 then 1 else a

theorem unit_ne (a : F) : unit a ≠ 0 := by
  unfold unit
  split <;> simp_all

def first (a u : F) := u / unit a
def second (a b u v : F) := v - b * first a u

theorem first_mul (a u : F) : unit a * first a u = u := by
  rw [first,mul_div_cancel₀ _ (unit_ne _)]

theorem minor {a : F} (ne : a ≠ 0) (b u v : F) :
    a * second a b u v = a*v-b*u := by
  have t := first_mul a u
  rw [unit,ite_eq_right ne] at t
  rw [second,mul_sub,mul_left_comm a b,t]

def change (a b u v : F) (leg : Bool) : F :=
  if a = 0 then
    if leg then second b a v u else first b v
  else if leg then second a b u v else first a u

theorem supported {a b u v : F} {leg : Bool} (nz : change a b u v leg ≠ 0) :
    u ≠ 0 ∨ v ≠ 0 := by
  by_contra! h
  simp [h,change,second,first] at nz

theorem two {a b u v : F} (nz : a ≠ 0 ∨ b ≠ 0) (t : change a b u v true ≠ 0) :
    a*v-b*u ≠ 0 := by
  by_cases z : a = 0
  · have h := nz.resolve_left (not_not.mpr z)
    simp only [change,ite_eq_left z] at t
    rw [← neg_sub,← minor h]
    exact neg_ne_zero.mpr (mul_ne_zero h t)
  · simp only [change,ite_eq_right z,ite_true] at t
    rw [← minor z]
    exact mul_ne_zero z t

def table (A : Mat F r p) (q : Fin p → Fin r) : Mat F r p :=
  of fun x j => change (A (q j.1) (j.1,false)) (A (q j.1) (j.1,true))
    (A x (j.1,false)) (A x (j.1,true)) j.2

theorem mem_iff {V : Submodule F (Fin r → F)} (a b : F) (u v : Fin r → F) :
    (∀ i : Bool, (fun x => change a b (u x) (v x) i) ∈ V) ↔ u ∈ V ∧ v ∈ V := by
  have main (z w : F) (c d : Fin r → F) :
      ((fun x => first z (c x)) ∈ V ∧ (fun x => second z w (c x) (d x)) ∈ V) ↔
      c ∈ V ∧ d ∈ V := by
    constructor
    · rintro ⟨h,k⟩
      have t := V.smul_mem (unit z) h
      have s := V.add_mem k (V.smul_mem w h)
      refine ⟨?_,?_⟩
      · simpa only [Pi.smul_def,smul_eq_mul,first_mul] using t
      · simpa only [Pi.smul_def,smul_eq_mul,Pi.add_def,second,sub_add_cancel] using s
    · rintro ⟨h,k⟩
      have t : (fun x => first z (c x)) ∈ V := by
        simpa only [Pi.smul_def,smul_eq_mul,first,div_eq_inv_mul] using
          V.smul_mem (unit z)⁻¹ h
      exact ⟨t,V.sub_mem k (V.smul_mem w t)⟩
  rw [Bool.forall_bool]
  by_cases h : a = 0
  · simp only [change,ite_eq_left h,ite_true,Bool.false_eq_true,ite_false]
    exact (main b a v u).trans and_comm
  · simp only [change,ite_eq_right h,ite_true,Bool.false_eq_true,ite_false]
    exact main a b u v

theorem plane_eq (A : Mat F r p) (q : Fin p → Fin r) (i : Fin p) :
    plane (table A q) i = plane A i := by
  have eq (V : Submodule F (Fin r → F)) : plane (table A q) i ≤ V ↔ plane A i ≤ V := by
    simp only [plane,Submodule.span_le,Set.range_subset_iff]
    conv_rhs => rw [Bool.forall_bool]
    exact mem_iff (V := V) (A (q i) (i,false)) (A (q i) (i,true))
      (A.col (i,false)) (A.col (i,true))
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

end NR53.Legs
