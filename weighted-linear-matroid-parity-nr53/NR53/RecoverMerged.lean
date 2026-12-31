import NR53.RecoverReturn

/-! Adjoin a test as a genuine extra coordinate of an alternating form. Both new axes can lie on the same side of a bipartite table. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}

section
variable {V : Type} [AddCommGroup V] [Module F V]

def extra (A : Form F V) (c : Dual F V) : Form F (F × V) where
  val := LinearMap.mk₂ F
    (fun x y : F × V => x.1 * c y.2 - y.1 * c x.2 + A.val x.2 y.2)
    (by intros;simp [add_mul,mul_add]; ring)
    (by intros;simp [smul_eq_mul];ring)
    (by intros;simp [add_mul,mul_add];ring)
    (by intros;simp [smul_eq_mul];ring)
  alt := fun x => by
    change x.1 * c x.2 - x.1 * c x.2 + A.val x.2 x.2 = 0
    rw [sub_self,A.alt,zero_add]

def attach (f : I → V) : Option I → F × V
  | none => (1,0)
  | some i => (0,f i)

omit [Fintype I] [DecidableEq I] in
theorem attached (A : Form F V) (c : Dual F V) (f : I → V) :
    (extra A c).table (attach f) = border (A.table f) (c ∘ f) := by
  have a (x y : F × V) : (extra A c).val x y =
      x.1 * c y.2 - y.1 * c x.2 + A.val x.2 y.2 := rfl
  ext (_|i) (_|j) <;> simp [Form.table,border,a,attach]

end

/-! The two gates and all private scalars compile into precisely the matrix whose inverse column encodes the parent response. -/
section
open Cofactor
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Space (F I V : Type) := F × F × Body F I V
abbrev Gates (V : Type) := Option (Option (V × Bool))

def input (d : I → F) : Dual F (Body F I V) :=
  (dotProductEquiv F I d).comp (LinearMap.fst F _ _)

def combined (A : Form F (I → F)) (d z : I → F) : Form F (Space F I V) :=
  extra (extra (cross A) (input d)) ((input z).comp (LinearMap.snd F _ _))

def arm (g : V → F) (m : V × Bool → I → F) : Gates V → Space F I V :=
  attach (attach (seat g m))

def addGates : Body F I V →ₗ[F] Space F I V :=
  (LinearMap.inr F F _).comp (LinearMap.inr F F _)

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem pin (g : V → F) (m : V × Bool → I → F) (i : V) :
    arm g m (some (some (i,false))) = addGates (m (i,false),axis F (i,false)) := by
  change addGates (seat g m (i,false)) = _
  rw [fixed]

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem directionAt (g : V → F) (m : V × Bool → I → F) (i : V) :
    arm g m (some (some (i,true))) =
      g i • addGates (token F I i) + (addGates.comp inject) (m (i,true)) := by
  change addGates (seat g m (i,true)) = _
  rw [flexible,map_add,map_smul]
  rfl

theorem expressed (A : Form F (I → F)) (g : V → F) (m : V × Bool → I → F)
    (d z : I → F) :
    (combined A d z).table (arm g m) =
      border (inside A g m d) (Skew.cons 0 (project m z)) := by
  have a : input d ∘ seat g m = project m d := rfl
  have b : ((input z).comp (LinearMap.snd F F _)) ∘ attach (seat g m) =
      Skew.cons 0 (project m z) := by
    ext (_|i)
    · change input z (0 : Body F I V) = 0
      exact map_zero _
    · rfl
  rw [combined,arm,attached,attached,a,b,matrix]
  rfl

theorem test (A : Form F (I → F)) (g : V → F) (m : V × Bool → I → F) (d z : I → F) :
    Regular ((combined A d z).table (arm g m)) ↔
      Test (merged A g m) (project m d) (project m z) 0 := by
  rw [expressed];rfl

end

end NR53.Wedge.Recover
