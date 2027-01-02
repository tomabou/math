import NR15.Fathom.Spans

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Fathom

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook
local notation "Y₀" => file n d κ
local notation "V₀" => Observed.ranges n κ D p₀
local notation "Z₀" => Fast.cache Y₀ V₀
local notation "P₀" => Old.area n κ


theorem depth_eq (κ : Replace.Packet F) (d : ℕ) (i : Fin n) (o : ℕ) :
    Fast.depth (file n d κ) i.val o = NR15.Root.High.Logbook.count κ i o := by
  induction o with
  | zero => rfl
  | succ o ih =>
    by_cases e : i ∈ Old.area n κ o
    · rw [Fast.depth_add (x:=file n d κ) (o:=o) (i:=i.val) e,NR15.Root.High.Logbook.succ e,ih]
    rw [Fast.depth_skip (x:=file n d κ) (o:=o) (i:=i.val) e,NR15.Root.High.Logbook.equal e,ih]

variable (h : Hull.Given n d N H Q κ D p₀ μ m)
include h

theorem listed : Sparse.Listed n d (Y₀) (V₀) := by
  refine ⟨rfl,correct_spans h,fun o l => (h.proper l).addr,fun o l => (h.proper l).diag,?_⟩
  intro o l i q
  change rowBits n d i = rowBits n d (Old.pin n κ o)
  rw [rowBits,rowBits,decide_eq_decide]
  exact (h.proper l).color i q

theorem depth (g : o < κ.1) (i : Fin n) :
    Fast.height (Z₀) i.val o = NR15.Root.High.Logbook.count κ i o :=
  ((correct_spans h).height_eq i.isLt g.le).trans (depth_eq ..)

theorem flagged_at (b : k < D.1) (l : cut D k ≤ o) (e : o < cut D (k+1)) :
    Ruler.entries n (V₀) m k ≤ o ↔ Reel.flagged κ μ o :=
  Ruler.entries_spec (root:=id) (H:=Middle.silent F n) (correct_spans h) rfl h.bits b l e


end NR15.Fathom
