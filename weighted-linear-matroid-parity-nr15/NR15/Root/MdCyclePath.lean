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


def names (e : Fin n ≃ Fin n) (f : Fin n → Fin n) := fun i => e.symm (f (e i))
def pairs (e : Fin n ≃ Fin n) (f : Fin n → Fin n → Prop) := fun i j => f (e i) (e j)

theorem switch_eq (e : Fin n ≃ Fin n) (a : Fin n) (π : Fin n → ℤ) :
    switch (e a) π ∘ e = switch a (π ∘ e) := by
  funext i
  simp [switch,e.injective.eq_iff]

theorem edge_eq (e : Fin n ≃ Fin n) (a b : Fin n) (π : Fin n → ℤ) :
    edge (e a) (e b) π ∘ e = edge a b (π ∘ e) := by
  rw [edge,edge,switch_eq,switch_eq]

theorem step_eq (e : Fin n ≃ Fin n) (a b : Fin n) (π : Fin n → ℤ) (l : ℤ) :
    stretch (edge (e a) (e b) π) (e b) l ∘ e = stretch (edge a b (π ∘ e)) b l := by
  exact (stretch_at e.toEmbedding _ _ _).trans
    (congrArg (fun p => stretch p b l) (edge_eq e a b π))

theorem move_path (h : Ledger.Path X₀ π χ a₀ v) (e : Fin n ≃ Fin n) :
    ∃ w : Act F n, Ledger.Path (e ⁻¹' X₀) (π ∘ e) (χ ∘ e) (e.symm a₀) w ∧ Moved e v w := by
  obtain ⟨a,rfl⟩ := e.surjective a₀
  rw [e.symm_apply_apply]
  induction h with
  | initial m =>
    exact ⟨_,.initial m,⟨rfl,fun i => Iff.rfl,fun _ => rfl,rfl⟩⟩
  | @step v b l A _ mb pos law off ih =>
    obtain ⟨j,rfl⟩ := e.surjective b
    obtain ⟨w,h,p⟩ := ih
    have q := Crop.legal e.toEmbedding law
    change Legal (stretch (edge (e a) (e j) π) (e j) l ∘ e) (edge (e a) (e j) χ ∘ e)
      (A.pull ((incl F e.toEmbedding))) at q
    rw [step_eq,edge_eq] at q
    have z : ∀ i ∉ e ⁻¹' X₀, (A.pull ((incl F e.toEmbedding))).val (axis F i) = 0 := by
      intro i u
      apply row_zero
      intro j
      rw [at_entry,off (e.toEmbedding i) u];rfl
    refine ⟨_,.step h mb pos q z,⟨rfl,?_,?_,?_⟩⟩
    · intro i
      simp [Act.replace,p.touched,e.injective.eq_iff]
    · intro x
      change column (e j) A (v.map ((incl F e.toEmbedding) x)) =
        (incl F e.toEmbedding) (column j (A.pull ((incl F e.toEmbedding))) (w.map x))
      rw [p.action,col_map]
    change update j (A.pull ((incl F e.toEmbedding))) w.form = (update (e j) A v.form).pull ((incl F e.toEmbedding))
    rw [p.qform,update_eq]

def moveBase (e : Fin n ≃ Fin n) (B : Base V n) : Base V n where
  axis := e.symm ∘ B.axis
  area := fun g => e ⁻¹' B.area g
  price := fun g => B.price g ∘ e
  side := B.side ∘ e
  mem := fun g => by simpa using B.mem g
  apart := fun _ _ h => Disjoint.preimage e (B.apart _ _ h)

theorem path (h : Lineage B D) (e : Fin n ≃ Fin n) :
    ∃ D', Lineage (moveBase e B) D' ∧ ∀ g, Moved e (D g) (D' g) := by
  choose W u v using fun g => move_path (h g) e
  exact ⟨W,u,v⟩

theorem chain_eq (m : ∀ g, Moved e (D g) (D' g)) (u : ∀ g, Tracks e.toEmbedding (U g) (U' g))
    (x : List V) :
    Tracks e.toEmbedding (Ledger.chain B U D x) (Ledger.chain (moveBase e B) U' D' x) := by
  induction x with
  | nil => exact fun _ => rfl
  | cons g x ih =>
    have t := (m g).built (e.symm (B.axis g))
    rw [e.apply_symm_apply] at t
    exact ((u g).chain t).chain ih

theorem amount_eq (m : ∀ g, Moved e (D g) (D' g)) (g : V) :
    Ledger.amounts (moveBase e B) D' g = Ledger.amounts B D g := by
  let a := e.symm (B.axis g)
  let b := (D' g).pin
  change B.price g (e a) + switch a (B.price g ∘ e) b = gap (B.axis g) (D g).pin (B.price g)
  have r : e a = B.axis g := e.apply_symm_apply _
  rw [← switch_eq,Function.comp_apply,r,show e b = _ from (m g).pin]
  rfl

end NR53.Wedge.Spin.Deferred.Nested.Cycle
