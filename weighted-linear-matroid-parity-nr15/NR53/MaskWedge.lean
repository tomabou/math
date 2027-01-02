import NR53.Persistence
import NR53.TightUnique

/-! Restrict a filtered word to its own axes, then replace the
prices by any extension of those local prices. This lets many
disjoint openings share the same grading. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ} {x y : Ext F (I → F)}
  {w b : ℤ} {j : I} {L : Set I}

omit [Fintype I] in
theorem Exposure.forget_side (a : Exposure p s w b x y) : Exposure p 0 w 0 x y := by
  induction a with
  | nil => exact .nil
  | zero => exact .zero
  | add _ _ h m => exact h.add m
  | scale r _ h => exact h.scale r
  | up _ e h => exact h.up e
  | left i _ h => exact (h.left i).change rfl (zero_add _)

omit [Fintype I] in
theorem Exposure.forget_weight (a : Exposure p s w b x y) : Exposure 0 s 0 b x x := by
  induction a with
  | nil => exact .nil
  | zero => exact .zero
  | add _ _ h m => exact h.add m
  | scale r _ h => exact h.scale r
  | up _ _ h => exact h
  | left i _ h => exact (h.left i).change (zero_add _) rfl

omit [Fintype I] in
theorem Exposure.tight_weight (a : Exposure p s w b x y) : Exposure 0 s 0 b y y := by
  induction a with
  | nil => exact .nil
  | zero => exact .zero
  | add _ _ h m => exact h.add m
  | scale r _ h => exact h.scale r
  | up => exact .zero
  | left i _ h => exact (h.left i).change (zero_add _) rfl

def mask (F : Type) [Field F] (L : Set I) : (I → F) →ₗ[F] (I → F) :=
  restrictAxes (fun i => i ∈ L)

omit [Fintype I] in
theorem mask_axis (L : Set I) (j : I) :
    mask F L (axis F j) = if j ∈ L then axis F j else 0 := by
  ext i
  by_cases h : i = j
  · subst i; simp [mask,restrictAxes,ite_apply]
  · simp [mask,restrictAxes,axis,h,ite_apply]

omit [Fintype I] in
theorem OnAxes.masked (a : OnAxes L x) : push (mask F L) x = x := by
  induction a with
  | unit => rw [map_one]
  | zero => rw [map_zero]
  | add _ _ h v => rw [map_add,h,v]
  | scale c _ h => rw [map_smul,h]
  | left e _ h => rw [map_mul,h,basisElt,push_gen,mask_axis,ite_eq_left e]

theorem masked_focus (a : OnAxes L x) (v : j ∈ L) :
    push (mask F L) (focus j x) = focus j x := by
  have e : (coord F j).comp (mask F L) = coord F j := by
    ext z; simp [coord,mask,restrictAxes,v]
  have t : mask F L (response (coord F j) x) = response (coord F j) x := by
    rw [response,LinearMap.comp_apply,← first_push,← e,← cut_push,a.masked,e]
  rw [focus_def,map_add,map_smul,map_one,map_mul,basisElt,push_gen,push_gen,t,
    mask_axis,ite_eq_left v]

theorem open_grade (a : Exposure p s w b x y) (v : ∀ i, s i % 2 = 1)
    (e : b % 2 = 0) (h : OnAxes L x) (q : j ∈ L)
    {r : I → ℤ} (u : ∀ i ∈ L, r i = if j = i then 1 else -1) :
    Exposure r 0 0 0 x (focus j x) := by
  have m := (a.forget_weight.stretch_part v e j (show (0:ℤ) < 1 by decide)).forget_side
  conv => arg 5; rw [← h.masked]
  rw [← masked_focus h q]
  apply m.transport
  intro i
  rw [mask_axis]
  by_cases t : i ∈ L
  · rw [ite_eq_left t]
    exact (Exposure.atom r 0 i).change (by simp [stretch,u i t]) rfl
  · rw [ite_eq_right t,map_zero]
    exact .zero

end NR53.Wedge
