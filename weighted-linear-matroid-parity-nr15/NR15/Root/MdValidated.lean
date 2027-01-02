import NR15.Root.MdBrushClose
import NR15.Root.MdChamberPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pivot

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}


open NR15.Laurel NR15.Root.Weave NR53.Postorder NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid NR53.Branched.UpperFile
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Phys NR53.Wedge.Recover NR53.Branched.Restitch
section
variable {z : Wave F} [NeZero z.width]
  {r ρ φ : Fin z.width → Fin z.width} {d : Upper (Fin z.width)}
  {π₀ τ q : Fin z.width → ℤ} {δ : Fin z.width → Bool}
  {Δ₀ : Set (Fin z.width)} {Z₀ W : List (Fin z.width)} {w b₀ : ℤ}
  {T T₁ : FamilyOut F (Fin z.width)}
  {M C B : Form F (Fin z.width → F)}
  {E E₁ : Ext F (Fin z.width → F) ≃ₗ[F] Ext F (Fin z.width → F)}
  {t₀ y₀ : Ext F (Fin z.width → F)}

open NR15.Root.Slice NR15.Root.Tidy Matrix
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair.Actual.Forest NR53.Contacts.Remap
open NR53.Postorder.Split
variable {N H a R₀ M₀ P₀ Q₀ d₀ : ℕ}
  {D D₁ : Postorder.Split.Table} {p₀ p₁ : Mem ℕ}
  {V V₀ V₁ : Grid F} {r₁ : Fin z.width → Fin z.width}
local notation "J₀" => Z₀++W
local notation "K₀" => Spin.physical (forestForm M E)
local notation "K₁" => Spin.physical (forestForm C E₁)
local notation "χ₀" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Wave.board z)) (Fin.val i)
local notation "χ₁" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Prod.fst (Prod.fst (Prod.fst (Wave.answer z))))) (Fin.val i)
local notation "ν₀" => Wave.old z
local notation "ν₁" => Prod.snd (Prod.fst (Wave.answer z))


open NR15.Root.Needles NR15.Tier.Track Finset
variable {s₀ l₀ e₀ : ℕ} {β : ℤ} {μ : Replace.Packet F}


def Limited (κ : Archive F (Fin n)) (π₀ : Fin n → ℤ) (Δ₀ : Set (Fin n)) (s : ℕ) :=
  ∀ ⦃ν β cut⦄, Regraded κ ν β π₀ Δ₀ → Touches ν cut Δ₀ →
    ∑ k ∈ range ν.count, NR15.Height.tally ν cut k ≤ (s:ℤ)

variable (e : Wave.Ready z true d r ρ π₀ τ δ T E M Δ₀ W)
include e

theorem invoice (y : Exactly Δ₀ d.zone Z₀)
    (cost : Limited (orderTag z.width z.old) π₀ Δ₀ e₀)
    (p : Regraded (orderTag z.width z.old) (orderTag z.width μ) β π₀ Δ₀) :
    Invoice z.width μ (Marked z) e₀ := by
  refine ⟨J₀,fun i => (e.marked y i).mp,fun cut h => cost p ?_⟩
  intro k v h₀
  obtain ⟨i,hi,hi'⟩ := h k v h₀
  have v' := v.trans_eq p.count
  have r := e.tape.taped.span.inside k (Nat.zero_le _)
    (show k < 0+d.nodes by rw [Nat.zero_add,← e.length];exact v') i ((p.zones k v' i).mp hi')
  refine ⟨i,?_,hi'⟩
  rcases List.mem_append.mp hi with b|b
  · exact ((y i).mp b).2
  exact (e.outside _ b r).elim

set_option maxHeartbeats 1800000 in
theorem validate (y : Exactly Δ₀ d.zone Z₀)
    (g : Upper.Reversal d ρ φ π₀ τ (signs δ) E M w b₀ t₀ Z₀ W q T₁ E₁ C B)
    (o : Wave.Next z d r₁ φ (twist (J₀) π₀) q (switched δ (J₀)) T₁ E₁ C B)
    (g₀ : Weave.Rated z.width z.old d.zone π₀)
    (g₁ : Weave.Rated z.width (ν₁) d.zone (twist (J₀) π₀))
    (c₀ : Maid z.width N H a M₀ z.old D p₀ z.board.2.1)
    (c₁ : Maid z.width N H a M₀ z.job.refreshed z.notes z.mapAt z.answer.1.1.1.2.1)
    (h₁ : Deep (big (sort N H a) (χ₀)) d) (ri : Ripe d)
    (cost : Limited (orderTag z.width z.old) π₀ Δ₀ e₀)
    (height : (4*a+14)*e₀ ≤ H*Q₀)
    (zq : Conditions z (supplyAt z D p₀) (D.1+1) Z₀ N H s₀ l₀)
    (v : NR15.Root.Match.Lined (χ₀) (lowTable z.old z.board.2.1 N H a (K₀)) V) :
    let U := Pivot.first z D p₀ N H a V
    let W₀ := Pivot.last z N H a U
    Complete z D p₀ N H a M₀ Q₀ V U W₀ Z₀ s₀ l₀ ∧
    NR15.Root.Match.Lined (χ₁) (lowTable (ν₁) z.answer.1.1.1.2.1 N H a (K₁)) W₀ ∧
    Flip.Encodes (boards z U).2.2 (Spin.physical B) (switched δ (J₀)) := by
  let U := Pivot.first z D p₀ N H a V
  have m : Marked z = (fun i => i ∈ J₀) := funext fun i => propext (e.marked y i)
  have p : Regraded (orderTag z.width z.old) (orderTag z.width z.job.refreshed) 1 π₀ Δ₀ :=
    repriced e.attached.readable
  have f (i : Fin z.width) : z.flips i.val = true ↔ Marked z i := Iff.rfl
  have o₀ := arrange c₀ f (invoice e y cost (Regraded.id _ _ _)) height
  have o₁ := arrange c₁ f (invoice e y cost p) height
  have x : Back z N H a (J₀) (K₀) U := by
    unfold Back
    rw [← m]
    exact o₀.lifted v
  have r₀ := c₀.raw
  have q₀ := flip_rows e r₀ h₁ ri y g x
  have a₀ := stayed e g₀ o g₁ (fun i => (y i).trans
    ⟨And.right,fun h => ⟨e.contained h,h⟩⟩)
  have eq : (tip z U).2.1 = z.answer.1.1.1.2.1 := (row_bits z U).1
  refine ⟨⟨⟨o₀,⟨inferInstance,c₀,le_rfl⟩,rfl,read e r₀ y x⟩,zq,
    ⟨by rw [eq];exact o₁,rfl⟩⟩,?_,q₀.2⟩
  change NR15.Root.Match.Lined (χ₁) _ (Pivot.last z N H a U)
  rw [Pivot.last,eq]
  apply o₁.lowered
  erw [m,← a₀.table]
  exact fun i j h => q₀.1.row i j ((o.clear.color i).symm.trans h)

end
end NR15.Root.Pivot
