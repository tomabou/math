import NR15.Root.MdFolioFire
import NR15.Root.MdPeeled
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


def Part.shear (g : Part F n) (N H a : ℕ) := smallOp g.chart g.lit N H a n
def Part.lower (g : Part F n) (N H a : ℕ) :=
  g.medium.pull (primal (g.shear N H a))

theorem site_at {i : Fin n} (h : i ∈ c.hidden) :
    ∃ l β, c.Site l β ∧ i ∈ β.zone := by
  induction c with
  | real => exact h.elim
  | cut l β => exact ⟨l,β,⟨rfl,rfl⟩,h⟩
  | merge _ _ x y =>
    rcases (show _ ∨ _ from h) with g|g
    · obtain ⟨l,β,p,q⟩ := x g
      exact ⟨l,β,.inl p,q⟩
    obtain ⟨l,β,p,q⟩ := y g
    exact ⟨l,β,.inr p,q⟩
  | rise _ _ x => exact x h

theorem Stowed.block (v : Stowed g N H a b M) :
    Block (g.shape.hidden)ᶜ (g.shear N H a) := by
  refine (Thin.supported (pick:=fun k => ¬heavy n g.chart g.lit (Slice.sort N H a) k)
    v.bound.toRaw ?_ le_rfl).2
  intro k u j i r hi
  obtain ⟨l,β,d,m⟩ := site_at hi
  have h : Columns.Carries (orderTag n g.chart) 0 g.shape := ⟨_,_,_,_,_,_,_,v.ok.tape⟩
  exact j (upward _ _ (fun x hx => (same_site h d (Nat.zero_le _) (k:=k)
    (by rw [zero_add,←v.ok.length];exact u) m hx).mp r) (v.deep d))

theorem Stowed.physical (v : Stowed g N H a b M) :
    Flip.Encodes g.actual.1.board (Spin.physical (g.lower N H a)) g.bits := by
  rw [Part.lower,physical_pull,Court.image]
  refine ⟨v.ok.width,v.ok.values.color,?_,transport_alt _ (Form.table_alt _ _),?_⟩
  · have h := v.lined
    rw [v.tint] at h
    exact h
  exact Thin.through_graded v.bound.toRaw v.ok.values.alt v.ok.values.graded
    (fun k => ¬heavy n g.chart g.lit (Slice.sort N H a) k) le_rfl

theorem Stowed.closed (v : Stowed g N H a b M)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D) :
    Ledger.Closing (Binder.desk log g.z.owner g.actual.1.board) emb P₀.base D j₀ g.bits
      (g.lower N H a) :=
  Parent.closeLog st v.names v.physical rfl

theorem supported_every (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (e : Every (offers P₀.base D P₀.pieces P₀.ops P₀.offers) S₁ Δ y) :
    OnAxes g.shape.hidden y := by
  induction e with
  | empty => exact .unit
  | @more S i J J' x y z take it central rest ih =>
    refine OnAxes.product ?_ ih
    by_cases j : y = 0
    · rw [j];exact .zero
    have a := (P₀.data.storage st.1).loaded i 1 (by decide)
    have b := a.selected.sound (.more (by simp) it central (by
      rw [Set.diff_self];exact .empty)) (by rw [mul_one];exact j)
    have k : OnAxes (P₀.pieces i).zone (y*1) := b.1
    rw [mul_one] at k
    refine k.more ?_
    rw [P₀.data.zone]
    exact fun x h => (st.2.1.hidden x).mpr ⟨i,h⟩

theorem Stowed.keep (v : Stowed g N H a b M)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (e : Every (offers P₀.base D P₀.pieces P₀.ops P₀.offers) S₁ Δ y) :
    vac ((g.lower N H a).C y) = vac (g.medium.C y) := by
  have r := supported_every st e
  have q : push (primal (g.shear N H a)) y = y :=
    r.fixed (fun i l => primary v.block _ (not_not.mpr l))
  rw [Part.lower,← vac_push (primal (g.shear N H a)),← Form.natural,q]

end NR15.Root.Cargo
