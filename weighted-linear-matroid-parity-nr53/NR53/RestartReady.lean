import NR53.RestartDepot

/-! The output depot satisfies the ordinary search invariant with gate prices, signed pair fees and an exact test for each remaining set of unit columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff

section
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {a : ↥S} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
namespace Global
variable (z : Global τ x α q P₀ A₀ H f G)
variable {c : Mem F} (a₀ : Marks τ c) (u : UniformGate τ x.rows)

section

include z

include a₀ u

theorem chart (names : Names (layout τ) v) (rates : Rates (layout τ) J w L (leafFees n x.table))
    (m : BaseForm A J S (layout τ) (topForm H A₀)) :
    Chart A w J S L (depot x v c) z.hubs (outputs f G) (dummyRow τ) (mate τ) (gate τ) := by
  refine ⟨z.stacked a₀ u,?_,Subtype.val_injective,?_,?_,?_,?_,z.meaning rates m⟩
  · rw [paint]
    change Auxiliary _ _ _ _ (evalAt n x.fees) _
    rw [z.price]
    exact z.auxiliary
  · refine ⟨fun i => ⟨i,rfl⟩,?_,?_,?_⟩
    · rintro _ ⟨a,rfl⟩; exact ⟨a,rfl⟩
    · intro i j e
      dsimp only at e
      rw [mate_gate,mate_gate] at e
      exact unit_inj τ e
    · intro i
      rw [mate_gate]
      exact names.one i
  · exact fun i t => (z.fee i).trans (z.quiet _ t)
  · intro i
    rw [mate_gate]
    exact (z.fee _).trans ((z.outside _ (unit_out τ i)).trans (rates.solo i))
  · rintro _ ⟨i,⟨a,rfl⟩,rfl|rfl⟩
    · change (x.towers _).1 = 0
      rw [z.tower,z.external_pile (gate_out _ _)]
      rfl
    change (x.towers (mate τ (gate τ a)).val).1 = 0
    rw [mate_gate,z.tower,z.external_pile (unit_out _ _)]
    rfl

theorem reading :
    currentPin n (start (depot x v c) 0) = f ∧ entries n (start (depot x v c) 0) = Spin.physical H :=
  Phys.printed (z.stacked a₀ u).root.data

theorem prices :
    leafPrice n (start (depot x v c) 0) = leafFees n x.table := by
  rw [leafPrice,z.decode,(z.reading a₀ u).1]
  change startPrices _ _ (evalAt n x.fees) = _
  rw [z.price]
  exact funext fun i => (z.past i).2.symm

theorem slim (names : Names (layout τ) v) :
    Light S (depot x v c) := by
  refine ⟨?_,fun i => (names.one i).trans_lt (z.toDesign.light i)⟩
  change LeanAt x.width (start (depot x v c) 0)
  rw [z.size]
  intro i
  rw [side_eq,z.decode,(z.reading a₀ u).1]
  exact (z.part _ (z.fixed i)).thin

end

/-! The decoded forest is a trace of the entire input, retaining every signed pair toll and the separate contribution of each of its endpoints. -/
section

include z

include a₀ u

theorem source (names : Names (layout τ) v) (rates : Rates (layout τ) J w L (leafFees n x.table))
    (m : BaseForm A J S (layout τ) (topForm H A₀)) (signed : ∀ i, τ.toll (.inl i) = pairFee J w i) :
    Source A w J S τ (topForm H A₀) (tones n x.rows) (depot x v c) := by
  have y := z.reading (v:=v) a₀ u
  refine ⟨m,signed,z.size,⟨?_,?_,paint _ _ _ _,?_⟩,names.one,?_,?_⟩
  · rw [z.decode,y.1,y.2]
    exact ⟨_,z.trace⟩
  · rw [z.decode]
    exact fun i => (z.past i).1
  · intro k h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [z.prices a₀ u,signed]
    exact rates.pair i
  · intro i
    exact (z.head _).trans (congrArg Fin.val ((z.gate_eq i _).mpr (.inl rfl)))
  · intro i
    change c i.val ≠ 0 ↔ _
    rw [a₀ i]
    simp

theorem quotes (v : Addr) :
    Quotes.Exact (depot x v c).1.1.1.1.1 (start (depot x v c) 0) x.table.2 := by
  change Quotes.Exact x.width (start (depot x v c) 0) x.table.2
  rw [z.size]
  unfold Quotes.Exact
  rw [z.prices a₀ u]
  exact fun _ => rfl

end

end Global
end

/-! The stored arrays suffice to restart a search. Reuse of an index for recovering the selected pairs is stated separately and requires its full tape invariant. -/
section
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

abbrev Package (F : Type) := Refill.File F × Addr × Mem F

def convert (y : Package F) := surface y.1 y.2.1 y.2.2

structure Supports (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (l : Ordinary.Answer) (τ : Reprice.Task (Ordinary.Name p S) n)
    (y : Package F) (α : Spin.Structure (Fin n)) (q : Fin n → ℤ)
    (P₀ : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (H : Form F (Fin n → F)) : Prop extends Design τ y.1 α q P₀ A₀ H where
  listed : Names (layout τ) y.2.1
  marks : Marks τ y.2.2
  mask : Masks l J S
  board : Flip.Encodes y.1.table.1 (topForm H A₀) (rowBits n y.1.rows)
  uniform : UniformGate τ y.1.rows
  twin : Twin (layout τ) (tones n y.1.rows)
  basis : BaseForm A J S (layout τ) (topForm H A₀)
  fees : Rates (layout τ) J w L (leafFees n y.1.table)
  signed : ∀ i, τ.toll (.inl i) = pairFee J w i

namespace Supports
variable {y : Package F} (a : Supports A w L J S l τ y α q P₀ A₀ H)
include a

theorem holds : Holds A w L J S (layout τ) (convert y).1.1.1.1.1.2 (convert y).2.2 l (convert y).2.1 := by
  refine ⟨a.listed,a.mask,⟨_,_,a.basis,a.board,?_⟩,a.fees⟩
  rw [← side_eq]
  exact Flip.first_count a.small

theorem sync : InSync (layout τ) (topForm H A₀) (tones n y.1.rows) y.1.table := by
  refine ⟨same_board a.board,?_,a.twin⟩
  unfold shades
  rw [funext a.board.color]
  rfl

theorem restart :
    Ready A w J S L (convert y).1 ∧ Light S (convert y).1 ∧
    Source A w J S τ (topForm H A₀) (tones n y.1.rows) (convert y).1 ∧
    Quotes.Exact (convert y).1.1.1.1.1.1 (start (convert y).1 0) (convert y).2.1.2 := by
  obtain ⟨_,_,g⟩ := a.full
  exact ⟨(g.chart a.marks a.uniform a.listed a.fees a.basis).ready,
    g.slim a.marks a.uniform a.listed,
    g.source a.marks a.uniform a.listed a.fees a.basis a.signed,g.quotes a.marks a.uniform _⟩

theorem indexed {d₀ : Packing.IndexStack F} (e : Indexed τ (convert y).1 d₀) :
    Branched.Full A w L J S l (convert y) d₀ := by
  obtain ⟨b,c,d,e'⟩ := a.restart
  exact ⟨⟨c,b,n,τ,_,_,d,a.holds,e,a.sync⟩,e'⟩

end Supports

end

end NR53.Branched.Restart
