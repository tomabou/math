import NR15.Tier.ZeBlock
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill
open Postorder.Split Contacts.Remap
open NR15.Radius
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k o t m b l r : ℕ}
  {x y : Refill.File F} {vs ws : Fast.Ranges} {marks : Mem Bool} {μ : Fin n → Prop}
  {i j : Fin n} {δ : ℤ} {v : Fast.Totals} {earliest : Mem ℕ}
  {root : Fin n → Fin n} {H H' : Form F (Fin n → F)} {color : Fin n → Bool}
  {ι : Type*} {T : ι → ℝ}
variable [NeZero n]
local notation "R" => Old.route root x H
local notation "S" => Old.route root y H'
local notation "dv" => Prod.fst vs
local notation "ks" => cut dv k
local notation "ke" => cut dv (k+1)


open NR15.Filtered NR53.Repair.Actual.Sparse
variable {a : ℕ} {sel : Mem Bool} {f : ℕ → Prop} {u : Route F n (Fin n)} {masks : Masks}


theorem slice_clear (h : Sparse.Listed n a x vs) (p : k < vs.1.1) :
    sliceCol n x vs sel k (pivotAt n x vs k) = 0 := by
  by_contra w
  obtain ⟨_,y,_,t,_,z⟩ := event h p w
  have b := h.off _ (y.trans_le (h.good.partition.upper p))
  rw [z] at b
  exact t b

theorem slice_side (h : Sparse.Listed n a x vs) (p : k < vs.1.1)
    (e : sliceCol n x vs sel k i ≠ 0) :
    rowBits n a i = rowBits n a (pivotAt n x vs k) := by
  obtain ⟨_,y,_,t,_,z⟩ := event h p e
  rw [← z]
  exact h.support _ (y.trans_le (h.good.partition.upper p)) _ t

theorem slice_count (h : Sparse.Listed n a x vs)
    (w : ∀ o < x.count, sel o = true → looseRow u (R) (checkpoints ws.1) μ δ o)
    (i : Fin n) :
    ((range vs.1.1).filter (fun k => sliceCol n x vs sel k i ≠ 0)).card ≤
      (loose u (R) x.count (checkpoints ws.1) μ δ i).card := by
  apply card_le_card_of_injOn (fun k => vs.2.2 k i.val)
  · intro k j
    obtain ⟨p,l⟩ := mem_filter.mp j
    have p₁ := mem_range.mp p
    obtain ⟨_,e,y,d,_⟩ := event h p₁ l
    have b₀ := e.trans_le (h.good.partition.upper p₁)
    have b₁ := w _ b₀ y
    exact mem_filter.mpr ⟨mem_range.mpr b₀,d,b₁.2,b₁.1⟩
  intro k j k' j' e
  obtain ⟨p,l⟩ := mem_filter.mp j
  obtain ⟨q,m⟩ := mem_filter.mp j'
  have p₁ := mem_range.mp p
  have p₂ := mem_range.mp q
  obtain ⟨a,b,_⟩ := event h p₁ l
  obtain ⟨a',b',_⟩ := event h p₂ m
  rcases lt_trichotomy k k' with g|g|g
  · exact ((b.trans_le ((h.good.partition.mono g p₂.le).trans a')).ne e).elim
  · exact g
  exact ((b'.trans_le ((h.good.partition.mono g p₁.le).trans a)).ne e.symm).elim

end NR15.Ruler
