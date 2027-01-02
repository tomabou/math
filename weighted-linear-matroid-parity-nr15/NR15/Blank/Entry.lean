import NR15.Blank.Book
import NR15.Root.MdFrame
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Blank


open NR53 Matrix Finset Module Skew NR53.Branched NR53.Wedge
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Recover NR53.Phys NR53.Repair
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {n k : ℕ}
  {f : Fin n → Fin n → Prop} {c d : Upper (Fin n)}
  {ρ φ : Fin n → Fin n} {χ π τ : Fin n → ℤ} {x : Binder F}
  {U : Parent F (Fin 0) n k f} {D : Fin 0 → Act F n}
local notation "emb" => Function.Embedding.refl (Fin n)


open NR15.Flag.Macro.Migrate
open NR53.Branched.UpperFile NR15.Root.Solo NR15.Root.Cargo
open NR15.Root.Mid NR15.Root.Pivot NR15.Root.Weave
open NR53.Branched.Rescan.Period
variable [NeZero n] {N H a b M m j T : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {g : Part F n} {z : EntryData F} {task : Reprice.Task (Ordinary.Name p S₀) n}
local notation "rel₀" => mates (Branched.layout task)
local notation "P₀" => floor F (rel₀)
local notation "D₀" => acts F n
local notation "x₀" => log F n

theorem void {B : Bool} {Q : FamilyOut F (Fin n)}
    {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    (v : Upper.Build B c ρ π τ χ Q E) (e : Entire c)
    (l : ℤ) (α : Spin.Structure (Fin n)) : ¬c.Site l α := by
  induction v with
  | real _ => exact id
  | cut _ j => exact (e _ j).elim
  | merge _ _ _ f g =>
    exact fun s => s.elim (f (fun _ h => e _ (.inl h))) (g (fun _ h => e _ (.inr h)))
  | raise _ _ _ _ _ _ _ _ _ f => exact f e
  | adjust _ _ _ f => exact f e

theorem launch (q : Seats task S g.shape g.bits) (e : Entire g.shape)
    (s : Scene A w L J ((Branched.layout task).restrict q.sub) g.shape g.owner g.fees g.endFee
      (signs g.bits) g.offer g.op g.edge (LinearEquiv.refl _ _) g.fees)
    (ready : Part.Ready g N H a b M) (v : Given task z g)
    (eq : g.bits = rowBits n m) (sort : NR15.Canopy.Sorted n g.chart) :
    Frame task A w L P₀ D₀ J S x₀ z 0 m N H a b M T g := by
  have x := now (F:=F) (ρ:=g.owner) (π:=g.fees) (χ:=signs g.bits) (rel₀) e
  refine ⟨⟨q,x,?_⟩,ready,v,eq,sort,?_⟩
  · rw [charge x,op]; exact s
  · exact fun l α h => (void s.build e l α h).elim


end NR15.Blank
