import NR15.Rudder.Select

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rudder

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

open NR15.Filtered NR15.Radius NR15.Ruler NR15.Fathom
variable {file₀ : Refill.File F} {r₁ : ℕ} {sel₀ : Mem Bool}
local notation "Q₀" => Old.route (id : Fin n → Fin n) file₀ (Middle.silent F n)


def chosenSet (l : ℕ) (f : ℕ → Prop) := (range l).filter f

theorem points (h : Sparse.Listed n d file₀ vs)
    (w : ∀ o < file₀.count, sel o = true → f o)
    (t : ∀ k < file₀.count, ∀ i, Old.delta n file₀.tape k i ≠ 0 → i ∈ Old.area n file₀.tape k)
    (i : Fin n) :
    ∑ k ∈ range vs.1.1, (if Ruler.output file₀ vs sel k i.val ≠ 0 then 1 else 0:ℕ) ≤
      (parts file₀.tape (chosenSet file₀.count f) i).card := by
  rw [← Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  change ((range vs.1.1).filter (fun k => Ruler.sliceCol n file₀ vs sel k i ≠ 0)).card ≤ _
  apply card_le_card_of_injOn (fun k => vs.2.2 k i.val)
  · intro k j
    obtain ⟨p,l⟩ := mem_filter.mp j
    have p₁ := mem_range.mp p
    obtain ⟨_,e,y,d,_⟩ := Ruler.event h p₁ l
    have b₀ := e.trans_le (h.good.partition.upper p₁)
    have b₁ := w _ b₀ y
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr b₀,b₁⟩,t _ b₀ _ d⟩
  intro k j k' j' e
  obtain ⟨p,l⟩ := mem_filter.mp j
  obtain ⟨q,m⟩ := mem_filter.mp j'
  have p₁ := mem_range.mp p
  have p₂ := mem_range.mp q
  obtain ⟨a,b,_⟩ := Ruler.event h p₁ l
  obtain ⟨a',b',_⟩ := Ruler.event h p₂ m
  rcases lt_trichotomy k k' with g|g|g
  · exact ((b.trans_le ((h.good.partition.mono g p₂.le).trans a')).ne e).elim
  · exact g
  exact ((b'.trans_le ((h.good.partition.mono g p₁.le).trans a)).ne e.symm).elim



end NR15.Rudder
