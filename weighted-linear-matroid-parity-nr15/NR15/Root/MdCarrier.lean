import NR15.Root.MdLamps
import NR15.Root.MdFlexible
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


/-- Proof information and one resident compressed sheet. Only the scroller is kept. -/
structure Part (F : Type) [Field F] (n : ℕ) where
  z : Shelf F
  grid : Grid F
  cuts : Postorder.Split.Table
  index : Mem ℕ
  shape : Upper (Fin n)
  root : Fin n → Fin n
  owner : Fin n → Fin n
  fees : Fin n → ℤ
  endFee : Fin n → ℤ
  bits : Fin n → Bool
  offer : FamilyOut F (Fin n)
  op : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
  edge : Form F (Fin n → F)

namespace Part
variable (z₀ : Part F n)
abbrev chart := z₀.z.old
abbrev lit := z₀.z.board.2.1
abbrev medium := forestForm z₀.edge z₀.op
abbrev actual := wheel z₀.z z₀.grid z₀.cuts z₀.index
abbrev piles := textBook z₀.actual

abbrev Ready (N H a b M : ℕ) := Tilt.StoredRoll n N H a b M z₀.z z₀.grid z₀.cuts z₀.index
  z₀.shape z₀.root z₀.owner z₀.fees z₀.endFee z₀.bits z₀.offer z₀.op z₀.edge

def bound (b M : ℕ) (N H : ℕ) := Slice.Depth n z₀.chart
  (marked N H b z₀.bits z₀.chart) (M*M)

end Part

variable {g f : Part F n} {x : Folio F}

structure Couple (g f : Part F n) (x : Folio F) : Prop where
  upper : x.upper = g.chart
  lower : x.tape = f.chart
  lit : x.lit = g.lit
  cold : x.cold = f.lit

theorem data (v : Part.Ready g N H a b M) :
    Uses n g.chart g.piles ∧ Bounded g.piles n N := by
  have y : g.z.width = n := v.ok.width
  have z : g.piles = (decorate n g.chart g.cuts g.index).columns := by
    change (decorate g.z.width g.chart g.cuts g.index).columns = _
    rw [y]
  rw [z]
  refine ⟨v.tray.bound.used v.tray.cpt,fun i h => (v.tray.bound.bounded i h).trans ?_⟩
  have := v.tray.run
  have := v.tray.room.cols
  omega

theorem compact (v : Part.Ready g N H a b M) :
    Modest n H (Bands.colors n g.lit) := by
  change Modest n H (Bands.colors n g.z.board.2.1)
  rw [v.tray.tint]
  exact ⟨v.tray.rows⟩

theorem long (v : Part.Ready g N H a b M) :
    g.chart.1 ≤ 2*(2*n+1) := concise_packed v

theorem colors (v : Part.Ready g N H a b M) : signs g.bits = palette n g.lit :=
  congrArg signs v.tray.tint.symm

theorem rendered (v : Part.Ready g N H a b M) :
    Cut.Deep (Cut.big (Slice.sort N H a) (Bands.colors n g.lit)) g.shape := by
  change Cut.Deep (Cut.big (Slice.sort N H a) (Bands.colors n g.z.board.2.1)) g.shape
  rw [v.tray.tint]
  exact v.tray.leaves.deep v.ok.lasting v.ok.tape

variable (v : Part.Ready g N H a b M) (j : Part.Ready f N H a b M)
  (p₀ : Couple g f x)
  (q : Colors x.notice x.orders x.lit x.cold B D base Γ x.upper x.tape ν Δ s
    g.shape g.owner g.fees f.fees g.medium u σ)
  (mask₀ : ∀ i : Fin n, x.mask i.val = true ↔ i ∈ Δ)

include v p₀ q

theorem present (g₁ : I) : ∃ i ∈ B.area g₁, x.lit i.val = true := by
  obtain ⟨_,_,t,v⟩ := q.maps.sync.hit g₁
  obtain ⟨i,h,d⟩ := ((rendered ‹Part.Ready g N H a b M›) t).2
  rw [p₀.lit]
  exact ⟨i,(v.zone i).mpr h,d⟩

theorem light_after : Modest n H s := q.modest (by rw [p₀.lit]; exact compact v)

include j mask₀

theorem together :
    Rank.Together n N H (b+1) M x g.piles f.piles := by
  have y : x.width = n := by
    unfold Folio.width
    rw [p₀.lower]; exact j.tray.bound.sound.width
  have u₁ := compact v
  have u₂ := compact j
  rw [← p₀.lit] at u₁
  rw [← p₀.cold] at u₂
  have h := present v p₀ q
  have u₃ := q.modest u₁
  have count := plan_busy q mask₀ h u₁ u₂ u₃
  let new := fun k => if e : k < n then s ⟨k,e⟩ else false
  have col : Bands.colors n new = s := by
    funext i; simp [Bands.colors,new,i.isLt]
  apply Rank.together (r₁:=new) (d₁₀:=g.cuts) (d₂:=f.cuts) (md:=g.index) (me:=f.index)
    q.maps y _ _ _ _ h _ _ count q.high q.low _ _ (data v).2 (data j).2
  · rw [p₀.upper,p₀.lit]; exact v.tray.permit.toLayout
  · rw [p₀.lower,p₀.cold]; exact j.tray.permit.toLayout
  · rw [p₀.upper,p₀.lit]; exact v.tray.cpt
  · rw [p₀.lower,p₀.cold]; exact j.tray.cpt
  · intro i h
    rw [show new i.val = s i from congrFun col _]
    exact q.paint.marked _ ((mask₀ _).mp h)
  · rw [col]; exact q.paint.heights
  · rw [p₀.upper];exact (data v).1
  · rw [p₀.lower];exact (data j).1

theorem amounts :
    x.raw.plan.1 ≤ 64*n ∧ x.raw.plan.1 + 1 ≤ H*H - lights s := by
  apply plan_amount q mask₀ (present v p₀ q) _ _ (light_after v p₀ q)
    (together v j p₀ q mask₀)
  · rw [p₀.lit]; exact compact v
  rw [p₀.cold]; exact compact j

end NR15.Root.Cargo
