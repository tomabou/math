import NR15.Root.MdRange
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

/-- Raw slots suffice at partial depth. For a full rebuild it is enough
to bound the dark rows and the actual postorder blocks. Raw white chains
may have arbitrarily many slots. -/
def Depth (n : ℕ) (κ : Replace.Packet F) (pick : ℕ → Prop) (t : ℕ) :=
  ∀ i : Fin n, #((range κ.1).filter fun k => pick k ∧ i ∈ Old.area n κ k) ≤ t

def Relaxed (n : ℕ) (κ : Replace.Packet F) (χ : Fin n → Bool)
    (D : Postorder.Split.Table) (pick : ℕ → Prop) (t : ℕ) :=
  Depth n κ pick t ∨ (100*Fintype.card {i // χ i = true}+10 ≤ t ∧ D.1+1 ≤ t)

theorem Relaxed.increase (g : Relaxed n κ χ D pick t) (w : t ≤ s) :
    Relaxed n κ χ D pick s :=
  g.imp (fun e i => (e i).trans w) (fun e => ⟨e.1.trans w,e.2.trans w⟩)

theorem Relaxed.map {ν : Replace.Packet F} {above : ℕ → Prop}
    {ρ : Fin n → Bool} {D₀ : Postorder.Split.Table} (g : Relaxed n κ χ D pick t)
    (v : Depth n κ pick t → Depth n ν above t)
    (d : Fintype.card {i // ρ i = true} ≤ Fintype.card {i // χ i = true})
    (z : D₀.1+1 ≤ D.1+1 ∨ D₀.1+1 ≤ 100*Fintype.card {i // χ i = true}+10) :
    Relaxed n ν ρ D₀ above t :=
  g.imp v (fun e => ⟨by omega,by omega⟩)

theorem Relaxed.mono {above : ℕ → Prop} (y : Relaxed n κ χ D pick t)
    (g : ∀ k < κ.1, above k → pick k) : Relaxed n κ χ D above t := by
  refine y.imp (fun h i => ?_) id
  apply le_trans _ (h i)
  apply card_le_card
  intro k e
  obtain ⟨a,b,d⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨a,g _ (mem_range.mp a) b,d⟩

end NR15.Root.Slice
