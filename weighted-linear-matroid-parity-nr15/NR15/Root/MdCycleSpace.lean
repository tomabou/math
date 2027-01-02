import NR15.Root.MdCycleAct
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


theorem undo_axis (e : Fin n ≃ Fin n) (x : Fin n → F) :
    incl F e.symm.toEmbedding (incl F e.toEmbedding x) = x := by
  ext i
  have y := coord_eq e.symm (e i) (incl F e.toEmbedding x)
  rw [e.symm_apply_apply,coord_eq] at y
  exact y

theorem undo (e : Fin n ≃ Fin n) (x : Ext F (Fin n → F)) :
    push (incl F e.symm.toEmbedding) (push (incl F e.toEmbedding) x) = x := by
  induction x using Wedge.induction with
  | scalar => simp
  | add _ _ a b => rw [map_add,map_add,a,b]
  | left _ _ a => simp only [map_mul,push_gen,undo_axis,a]

def move (F : Type) [Field F] (e : Fin n ≃ Fin n) :
    Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F) where
  toFun := push (incl F e.toEmbedding)
  invFun := push (incl F e.symm.toEmbedding)
  left_inv := undo e
  right_inv := undo e.symm
  map_add' := map_add _
  map_smul' := map_smul _

theorem push_inj (e : Fin n ≃ Fin n) :
    Function.Injective (push (incl F e.toEmbedding)) :=
  (move F e).injective

theorem flipped (t : Tracks e.toEmbedding A₀ A₁) : Tracks e.symm.toEmbedding A₁ A₀ := by
  intro z
  apply push_inj e
  rw [← t]; exact (congrArg A₀ (undo e.symm z)).trans (undo e.symm (A₀ z)).symm

theorem onAxes {S₁ S₂ : Set (Fin n)} {x : Ext F (Fin n → F)}
    (m : ∀ i ∈ S₁, e i ∈ S₂) (a : OnAxes S₁ x) :
    OnAxes S₂ (push (incl₀) x) := by
  induction a with
  | unit => rw [map_one];exact .unit
  | zero => rw [map_zero];exact .zero
  | add _ _ a b => rw [map_add];exact a.add b
  | scale c _ a => rw [map_smul];exact a.scale c
  | left u _ a => rw [map_mul,into];exact .left (m _ u) a

theorem within {X₁ : Set (Fin n)} (t : Tracks e.toEmbedding A₀ A₁)
    (eq : ∀ i, i ∈ X₁ ↔ e i ∈ X₀) (w : WithinAxes A₀ X₀) :
    WithinAxes A₁ X₁ := by
  intro Z d x y
  have q : X₀ ⊆ e.symm ⁻¹' Z := by
    intro i s
    exact d ((eq _).mpr (by simpa))
  have b : OnAxes (e.symm ⁻¹' Z) (push (incl₀) x) :=
    onAxes (e:=e) (fun i h => show e.symm (e i) ∈ Z from by simpa) y
  have z := w q b
  rw [t] at z
  simpa only [undo] using onAxes (e:=e.symm) (S₂:=Z) (fun _ h => h) z

theorem remote {X₁ : Set (Fin n)} (t : Tracks e.toEmbedding A₀ A₁)
    (eq : ∀ i, i ∈ X₁ ↔ e i ∈ X₀) (w : Remote A₀ X₀) : Remote A₁ X₁ := by
  intro i h x
  apply push_inj e
  rw [← t,map_mul,into,w (e.toEmbedding i) ((eq i).not.mp h),t,map_mul,into]

theorem confined {X₁ : Set (Fin n)} (t : Tracks e.toEmbedding A₀ A₁)
    (eq : ∀ i, i ∈ X₁ ↔ e i ∈ X₀) (w : Confined A₀ X₀) : Confined A₁ X₁ := by
  refine ⟨within t eq w.inside,remote t eq w.remote,?_,?_⟩
  · intro J E h u v x
    let E' := ((move F e).symm.trans E).trans (move F e)
    have p : Tracks e.toEmbedding E' E := by
      intro y
      change move F e (E ((move F e).symm (move F e y))) = move F e (E y)
      rw [LinearEquiv.symm_apply_apply]
    have a : Disjoint X₀ (e.symm ⁻¹' J) := Set.disjoint_left.mpr fun i g =>
      Set.disjoint_left.mp h ((eq (e.symm i)).mpr (by simpa))
    have m := w.commute a (within (flipped p) (fun _ => Iff.rfl) u)
      (remote (flipped p) (fun _ => Iff.rfl) v) (push (incl₀) x)
    rw [t,p,p,t] at m
    exact push_inj e m
  apply push_inj e
  rw [← t,map_one,w.one]

end NR53.Wedge.Spin.Deferred.Nested.Cycle
