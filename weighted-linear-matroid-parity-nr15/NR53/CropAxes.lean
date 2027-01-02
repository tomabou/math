import NR53.OneSideShort
import NR53.OneSideGroup

/-! Selection and extension of axes along any retained subfamily, including an empty subfamily. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop
open Matrix Finset Module Skew
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {e : J ↪ I}
  {i j k : J} {a b : I} {L : Set I} {M : Set J} {r : Bool} {w d l : ℤ}
  {p s π u t q : I → ℤ} {v : I → F} {h : v (e j) = 1}
  {H A K : Form F (I → F)} {P₀ P₁ : FamilyOut F I} {Q₀ Q₁ : FamilyOut F J}
  {B B' : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {G G' : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}
  {α β : Structure I} {α' β' : Structure J}
  {x y : Ext F (I → F)} {z z' : Ext F (J → F)}
  {κ : Archive F I} {φ : Archive F J} {o m : ℕ}
local notation "V" => I → F
local notation "W" => J → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)

section

variable (F) in
def incl (e : J ↪ I) : W →ₗ[F] V :=
  Matrix.toLin' (Matrix.of fun i j => axis F (e j) i)

variable (F) in
def take (e : J ↪ I) : V →ₗ[F] W where
  toFun x := x ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem incl_axis (e : J ↪ I) (i : J) : incl F e (axis F i) = axis F (e i) := by
  ext k
  rw [incl,Matrix.toLin'_apply]
  exact dot_axis _ _

theorem take_axis (e : J ↪ I) (i : J) : take F e (axis F (e i)) = axis F i := by
  ext k
  change axis F (e i) (e k) = _
  simp [axis,Pi.single_apply,e.injective.eq_iff]

theorem take_out (m : a ∉ Set.range e) : take F e (axis F a) = 0 := by
  ext k
  have d : e k ≠ a := fun t => m ⟨k,t⟩
  change axis F a (e k) = 0
  simp [axis,d]

theorem take_incl (e : J ↪ I) (z : W) : take F e (incl F e z) = z := by
  have h : (take F e).comp (incl F e) = LinearMap.id := by
    apply (Pi.basisFun F J).ext
    intro i
    rw [Pi.basisFun_apply]
    change take F e (incl F e (axis F i)) = axis F i
    rw [incl_axis,take_axis]
  exact LinearMap.congr_fun h z

theorem take_push (e : J ↪ I) (z : E) : push (take F e) (push (incl F e) z) = z := by
  induction z using Wedge.induction with
  | scalar => simp
  | add _ _ h k => rw [map_add,map_add,h,k]
  | left a x h => rw [map_mul,map_mul,h,push_gen,push_gen,take_incl]

theorem into (e : J ↪ I) (i : J) :
    push (incl F e) (basisElt F i) = basisElt F (e i) := by
  rw [basisElt,push_gen,incl_axis]

end

/-! Retained-axis maps commute with the normalized shear and with its full exterior operator. -/
theorem stretch_at (e : J ↪ I) (p : I → ℤ) (j : J) (l : ℤ) :
    stretch p (e j) l ∘ e = stretch (p ∘ e) j l := by
  funext i
  simp [stretch,e.injective.eq_iff]

theorem offset_at (e : J ↪ I) (v : V) (j i : J) :
    offset (e j) v (e i) = offset j (v ∘ e) i := by
  simp [offset,axis,Pi.single_apply,e.injective.eq_iff]

theorem incl_rebase (e : J ↪ I) (j : J) (v : V) (z : W) :
    rebase (e j) v (incl F e z) = incl F e (rebase j (v ∘ e) z) := by
  have m : (rebase (e j) v).comp (incl F e) = (incl F e).comp (rebase j (v ∘ e)) := by
    apply (Pi.basisFun F J).ext
    intro i
    rw [Pi.basisFun_apply]
    change rebase (e j) v (incl F e (axis F i)) = incl F e (rebase j (v ∘ e) (axis F i))
    rw [incl_axis,rebase_axis,rebase_axis,map_add,map_smul,incl_axis,incl_axis,offset_at]
  exact LinearMap.congr_fun m z

theorem incl_push (e : J ↪ I) (j : J) (v : V) (z : E) :
    push (rebase (e j) v) (push (incl F e) z) =
      push (incl F e) (push (rebase j (v ∘ e)) z) := by
  induction z using Wedge.induction with
  | scalar => simp
  | add _ _ h k => simp only [map_add,h,k]
  | left _ _ h => simp only [map_mul,push_gen,h,incl_rebase]

theorem step (e : J ↪ I) (A : Form F V) (j : J) (v : V) (z : E) :
    single (e j) v A (push (incl F e) z) =
      push (incl F e) (single j (v ∘ e) (A.pull (incl F e)) z) := by
  rw [single,A.natural,incl_push];rfl

def Tracks (e : J ↪ I) (B : D ≃ₗ[F] D) (G : E ≃ₗ[F] E) :=
  ∀ z, B (push (incl F e) z) = push (incl F e) (G z)

theorem Tracks.chain (g : Tracks e B G) (t : Tracks e B' G') :
    Tracks e (B.trans B') (G.trans G') := by
  intro z
  rw [LinearEquiv.trans_apply,g,t,LinearEquiv.trans_apply]

theorem travel (e : J ↪ I) (A : Form F V) (j : J) (v : V) (h : v (e j) = 1) :
    Tracks e (liftAt A (e j) v h) (liftAt (A.pull (incl F e)) j (v ∘ e) h) :=
  fun z => step e A j v z

end NR53.Wedge.Spin.Crop
