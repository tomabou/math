import NR15.Root.MdFolioProof
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}

open NR53.Recovery.Mid.Fir
variable {active : Mem Bool} {flags : Mem ℕ}

open NR15.Root.Court NR15.Root.Tidy NR15.Root.Thin
variable {S₁ : Set I} {y : Ext F (Fin n → F)}

open NR53.Recovery.Mid.Fir.Fast NR53.Substitute NR53.Substitute.Pool
variable {solver : NR53.Recovery.Book.Solver F} {C : ℕ}

open NR53.Wedge.Spin.Deferred.Circuit
open NR53.Elim
variable {pin : Fin n → Fin n}
local notation "χ₀" => signs g.bits

open NR53.Repair.Actual.Retie


structure Reserve (P : Parent F I n k rel₀) (base : I → ℕ) (stub : TagBase F)
    (N H a b M : ℕ) (f : Part F n) (active : Mem Bool) (flags : Mem ℕ) : Prop
    extends Dormant P base stub N H a b M f active flags where
  zone : ∀ i, i ∈ f.shape.zone ↔ ∃ j, i ∈ P.base.area j
  covers : Covers P.pieces f.shape
  bones : ∀ j, Spine (P.pieces j) f.root P.axis P.fees P.base.side
  strong : ∀ j, Weave.Strong (P.pieces j)

variable (v : Reserve P₀ base stub N H a b M₀ f active flags)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (liveSt : Stowed g N H a b M)

def needle (g f : Part F n) (i : Fin n) :=
  if i ∈ g.shape.hidden then f.root i else g.root i

def repoint (n : ℕ) (g f : Scroller F) (mask : Mem Bool) : Refill.Repoint.Input :=
  (n,tab 0 n (fun i => if g.1.cut i then f.1.owner i else g.1.owner i),f.1.cut,mask)

theorem hidden_inside {r : Fin n → Fin n}
    (u : Refill.Labels r ρ c) (i : Fin n) (hi : i ∈ c.hidden)
    (j : Fin n) (eq : r j = r i) : j ∈ c.hidden := by
  induction c with
  | real => exact hi.elim
  | cut => exact ((u i hi).2 j).mpr eq
  | merge _ _ a b => exact (show _ ∨ _ from hi).imp (a u.1) (b u.2)
  | rise _ _ a => exact a u hi

include liveSt
theorem Stowed.preserves (i : Fin n) : g.root i ∈ g.shape.hidden ↔ i ∈ g.shape.hidden :=
  ⟨fun r => hidden_inside liveSt.ok.labels _ r _ (liveSt.ok.fixed i).symm,
    fun r => hidden_inside liveSt.ok.labels _ r _ (liveSt.ok.fixed i)⟩

include v st
omit liveSt in
theorem Reserve.area : f.shape.zone = g.shape.hidden :=
  Set.ext fun i => (v.zone i).trans (st.2.1.hidden i).symm

omit liveSt in
theorem Reserve.maps : ∀ i ∈ g.shape.hidden, needle g f i ∈ g.shape.hidden := by
  intro i k
  rw [needle,ite_eq_left k,← v.area st]
  exact Carve.part v.ready.ok.labels _ ((v.area st).symm ▸ k) _ (v.ready.ok.fixed i)

theorem Reserve.fixed : ∀ i, needle g f (needle g f i) = needle g f i := by
  intro i
  by_cases z : i ∈ g.shape.hidden
  · have y := v.maps st i z
    rw [needle,ite_eq_left y,needle,ite_eq_left z,v.ready.ok.fixed]
  have y := mt (liveSt.preserves i).mp z
  simp only [needle,ite_eq_right z,ite_eq_right y,liveSt.ok.fixed]

theorem Reserve.areas : ∀ j, Spine (P₀.pieces j) (needle g f) P₀.axis P₀.fees P₀.base.side := by
  intro j
  have incl : (P₀.pieces j).zone ⊆ g.shape.hidden := by
    rw [P₀.data.zone]
    exact fun i p => (st.2.1.hidden _).mpr ⟨j,p⟩
  refine ⟨(upper_part (v.bones j).labels).2 _ (fun i r => ite_eq_left (incl r)) ?_,
    (v.bones j).leaves,(v.bones j).lasting⟩
  intro i t l eq
  have y : l ∈ g.shape.hidden := by
    by_contra f
    rw [show needle g _ l = g.root l from ite_eq_right f] at eq
    exact f ((liveSt.preserves l).mp (eq ▸ v.maps st i (incl t)))
  rw [needle,ite_eq_left (incl t),needle,ite_eq_left y] at eq
  exact Carve.part (v.bones j).labels _ t _ eq.symm

omit st in
theorem Reserve.input (mask : Mem Bool) :
    ∀ i : Fin n, (repoint n g.actual f.actual mask).2.1 i.val = (needle g f i).val := by
  intro i
  change tab 0 n (fun j => if g.z.cut j then f.z.owner j else g.z.owner j) i.val = _
  rw [tab_in _ _ i.isLt,liveSt.ok.names,v.ready.ok.names,needle]
  simp [liveSt.ok.virtual]
  split <;> rfl

end NR15.Root.Cargo
