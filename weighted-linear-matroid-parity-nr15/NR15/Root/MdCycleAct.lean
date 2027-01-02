import NR15.Root.MdCap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cycle
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Crop
open scoped symmDiff Classical
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B B' : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {i j a₀ b₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ Γ' : V → Upper (Fin n)} {U U' : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β β' : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F
local notation "Iso" => (Fin n → F) ≃ₗ[F] (Fin n → F)

variable {O O' : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E E' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}
  {e e' : Fin n ≃ Fin n} {v w : Act F n} {X₀ : Set (Fin n)}
local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "incl₀" => (incl F e.toEmbedding)


theorem coord_eq (e : Fin n ≃ Fin n) (i : Fin n) (x : Fin n → F) :
    incl F e.toEmbedding x (e i) = x i :=
  congrFun (take_incl e.toEmbedding x) i

theorem coord_comp (e : Fin n ≃ Fin n) (i : Fin n) :
    (coord F (e i)).comp (incl F e.toEmbedding) = coord F i :=
  LinearMap.ext (coord_eq e i)

theorem flip_map (e : Fin n ≃ Fin n) (i : Fin n) :
    Tracks e.toEmbedding (flip F (e i)) (flip F i) := by
  intro z
  rw [flip_apply,flip_apply,map_add,map_mul,into,cut_push,coord_comp];rfl

theorem col_map (e : Fin n ≃ Fin n) (i : Fin n) (H : Form F (Fin n → F)) (x : Fin n → F) :
    column (e i) H (incl F e.toEmbedding x) =
      incl F e.toEmbedding (column i (H.pull (incl F e.toEmbedding)) x) := by
  rw [column,column,step_apply,step_apply,map_add,map_smul,incl_axis]
  change _ + _ = _ + H.val (incl F e.toEmbedding (axis F i)) _ • _
  rw [incl_axis];rfl

theorem col_inv (e : Fin n ≃ Fin n) (i : Fin n) (H : Form F (Fin n → F)) (x : Fin n → F) :
    (column (e i) H).symm (incl F e.toEmbedding x) =
      incl F e.toEmbedding ((column i (H.pull (incl F e.toEmbedding))).symm x) := by
  apply (column _ _).injective
  rw [LinearEquiv.apply_symm_apply,col_map,LinearEquiv.apply_symm_apply]

theorem except (e : Fin n ≃ Fin n) (i : Fin n) (H : Form F (Fin n → F)) :
    (without (e i) H).pull (incl F e.toEmbedding) =
      without i (H.pull (incl F e.toEmbedding)) := by
  apply form_ext
  intro j k
  rw [at_entry]
  simp only [without,LinearMap.sub_apply,arc_val,LinearMap.smul_apply,at_entry]
  simp [coord,axis,Pi.single_apply,e.injective.eq_iff]

theorem update_eq (e : Fin n ≃ Fin n) (i : Fin n) (H K : Form F (Fin n → F)) :
    (update (e i) H K).pull (incl F e.toEmbedding) =
      update i (H.pull (incl F e.toEmbedding)) (K.pull (incl F e.toEmbedding)) := by
  let f := incl F e.toEmbedding
  rw [update,update,← except]
  apply form_ext
  intro j k
  change (K.plus (without (e i) H)).val
    ((column (e i) H).symm (incl F e.toEmbedding (axis F j)))
    ((column (e i) H).symm (incl F e.toEmbedding (axis F k))) = _
  rw [col_inv,col_inv]
  rfl

structure Moved (e : Fin n ≃ Fin n) (v w : Act F n) : Prop where
  pin : e w.pin = v.pin
  touched : ∀ i, i ∈ w.touched ↔ e i ∈ v.touched
  action : ∀ x, v.map (incl F e.toEmbedding x) = incl F e.toEmbedding (w.map x)
  qform : w.form = v.form.pull (incl F e.toEmbedding)

theorem Moved.built (v₀ : Moved e v w) (a : Fin n) :
    Tracks e.toEmbedding (v.op (e a)) (w.op a) := by
  have u : Tracks e.toEmbedding (change v.map) (change w.map) := by
    intro z
    change push v.map.toLinearMap (push (incl₀) z) =
      push (incl₀) (push w.map.toLinearMap z)
    induction z using Wedge.induction with
    | scalar => simp
    | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
    | left x y h =>
      rw [map_mul,map_mul,map_mul,map_mul,push_gen,push_gen,push_gen,push_gen,h]
      exact congrArg (fun t => gen F t * _) (v₀.action y)
  have k : Tracks e.toEmbedding (pairing v.form) (pairing w.form) := by
    rw [v₀.qform]
    exact fun z => v.form.natural _ z
  have y : Tracks e.toEmbedding (flip F v.pin) (flip F w.pin) := v₀.pin ▸ flip_map e _
  exact ((flip_map e a).chain u).chain (k.chain y)

end NR53.Wedge.Spin.Deferred.Nested.Cycle
