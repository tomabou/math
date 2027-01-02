import NR15.Root.MdShield
import NR15.Root.MdQuietEq
import NR15.Root.MdThinRate
import NR15.Root.MdPressed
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
open NR15.Filtered NR53.Repair.Actual
def brush (z : Wave F) (V : Grid F) : Wave F :=
  (((((z.width,z.board.2.1,V),z.fee)),z.old),z.2)

def boards (z : Wave F) (V : Grid F) : Wave.Output F :=
  let y := (brush z V).answer
  ((y.1.1,z.job.refreshed),y.2)

theorem row_bits (z : Wave F) (V : Grid F) :
    (brush z V).current.2.2.1 = z.current.2.2.1 ∧
    (brush z V).current.2.1 = z.current.2.1 := by
  change (Flip.run (brush z V).flipArg).2.1 = (Flip.run z.flipArg).2.1 ∧
    (Flip.run (brush z V).flipArg).1 = (Flip.run z.flipArg).1
  unfold Flip.run Flip.finish
  by_cases h : (Flip.build z.flipArg).2.1.1 = 0
  · have h' : (Flip.build (brush z V).flipArg).2.1.1 = 0 := h
    rw [ite_eq_left h,ite_eq_left h']
    exact ⟨rfl,rfl⟩
  have h' : (Flip.build (brush z V).flipArg).2.1.1 ≠ 0 := h
  rw [ite_eq_right h,ite_eq_right h']
  exact ⟨rfl,rfl⟩

theorem visibleEq (z : Wave F) (V : Grid F) :
    visible (brush z V).current = visible z.current := by
  rw [UpperFile.visible,UpperFile.visible,(row_bits z V).1,(row_bits z V).2]

theorem brush_capacity (v : Wave.Capacity z) : Wave.Capacity (brush z V) :=
  ⟨v.old,v.room,(row_bits z V).2.trans v.same,
    (congrArg Prod.fst (visibleEq z V)).trans_le v.rows⟩

def Back (z : Wave F) [NeZero z.width] (N H a : ℕ) (Z : List (Fin z.width))
    (K : Matrix (Fin z.width) (Fin z.width) F) (V : Grid F) :=
  Match.Lined (fun i => z.board.2.1 i.val)
    (Tidy.backed z.old z.board.2.1 N H a (fun i => i ∈ Z) K) V

def readJob (z : Wave F) (N H a : ℕ) (D : Postorder.Split.Table) (p₀ : Mem ℕ) :=
  (boundPacket z.width z.old,z.fee,z.live,
    Thin.gathered z.width N H a z.old D p₀ z.board.2.1 z.flips z.board.2.2)

local notation "J₀" => Z₀++W
local notation "K₀" => Spin.physical (forestForm M E)
local notation "K₁" => Spin.physical (forestForm C E₁)
local notation "χ₀" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Wave.board z)) (Fin.val i)
local notation "χ₁" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Prod.fst (Prod.fst (Prod.fst (Wave.answer z))))) (Fin.val i)
local notation "ν₀" => Wave.old z
local notation "ν₁" => Prod.snd (Prod.fst (Wave.answer z))

variable (e : Wave.Ready z true d r ρ π₀ τ δ T E M Δ₀ W)
include e

theorem same_bits : (χ₀) = δ := funext e.values.color

theorem read (r : Raw z.width (χ₀) z.old D p₀)
    (y : Exactly Δ₀ d.zone Z₀)
    (x : Back z N H a (J₀) (K₀) V) :
    readJob (brush z V) N H a D p₀ = z.job := by
  have g : Flip.Encodes z.board (K₀) (χ₀) := (same_bits e).symm ▸ e.values
  exact congrArg (fun R : Grid F => (boundPacket z.width z.old,z.fee,z.live,R))
    (Thin.gathered_ok (n:=z.width) (μ:=fun i => i ∈ J₀) (κ:=z.old) r g x (e.marked y))

theorem stayed
    (g : Weave.Rated z.width z.old d.zone π₀)
    (o : Wave.Next z d r₁ φ (twist (J₀) π₀) q (switched δ (J₀)) T₁ E₁ C B)
    (g₁ : Weave.Rated z.width (ν₁) d.zone (twist (J₀) π₀))
    (m : ∀ i, i ∈ Z₀ ↔ i ∈ Δ₀) :
    Same z.width z.old (ν₁) (fun i => i ∈ J₀) z.board.2.1 z.answer.1.1.1.2.1 := by
  have y (i : Fin z.width) : z.raised i.val = twist (J₀) π₀ i := congrFun o.fees i
  have s := NR15.Root.Labels.before e g o.tape g₁ y m
  have b (k : ℕ) (v : k < z.old.1) (w : ¬ Reel.flagged z.old (fun i => i ∈ J₀) k) :=
    s.same k ⟨v,fun i a b => w ⟨i,a,List.mem_append_left _ ((m i).mpr b)⟩⟩
  refine ⟨rfl,fun k v => (s.group _ v).symm,fun k v w => (b k v w).pin,
    fun k v w i => (b k v w).col i,?_⟩
  intro i u
  exact (e.values.color i).trans ((ite_eq_right u).symm.trans (o.clear.color i).symm)

theorem flip_rows
    (r₀ : Raw z.width (χ₀) z.old D p₀)
    (d₁ : Deep (big (sort N H a) (χ₀)) d) (ri : Ripe d)
    (y : Exactly Δ₀ d.zone Z₀)
    (g : Upper.Reversal d ρ φ π₀ τ (signs δ) E M w b₀ t₀ Z₀ W q T₁ E₁ C B)
    (x : Back z N H a (J₀) (K₀) V) :
    Flip.Encodes (boards z V).1.1.1
        (Tidy.backed z.old z.board.2.1 N H a (fun i => i ∈ J₀) (K₁)) (switched δ (J₀)) ∧
    Flip.Encodes (boards z V).2.2 (Spin.physical B) (switched δ (J₀)) := by
  let μ := fun i => i ∈ J₀
  let G := chain (Reel.step z.width z.old) (unmarked z.width z.old μ z.board.2.1 N H a) z.old.1
  have a₀ : Flip.Encodes (z.width,z.board.2.1,V) (Repair.transport G⁻¹ (K₀)) δ := by
    have v₀ : Flip.Encodes z.board (K₀) (χ₀) := (same_bits e).symm ▸ e.values
    rw [← same_bits e]
    exact Thin.encodes (μ:=μ) (n:=z.width) r₀ v₀.alt v₀.graded x
  let K := Spin.physical (B.plus (forestForm C E₁))
  have b₁ : Forest.Block {i | i ∉ J₀} G⁻¹ := (Thin.safe (μ:=μ) r₀).2
  have l : Flip.Encodes (Flip.run (brush z V).flipArg) (Repair.transport G⁻¹ K)
      (switched δ (J₀)) :=
    flip b₁ (g.pivoted.equations e.values.alt g.nodup g.regular) g.nodup
      ((B.plus (forestForm C E₁)).table_alt _) a₀ (e.marked y)
  have eq : K = (K₁) + Spin.physical B := by
    rw [add_comm]
    rfl
  have h : Refill.Repoint.InputOK z.nextLabels r d Z₀ := by
    refine ⟨rfl,e.fixed,e.names,e.virtual,?_⟩
    intro i
    exact (e.picks _).trans ((show i ∈ Δ₀ ↔ i ∈ d.zone ∧ i ∈ Δ₀ from
      ⟨fun h => ⟨e.contained h,h⟩,And.right⟩).trans (y i).symm)
  exact prune_flip (w:=z.nextLabels) (protected_hidden (μ:=μ) r₀ e.tape e.length ri d₁).2
    eq l (within_iff e.labels h) (fun _ _ d => g.display.off d)
    (fun _ _ d => g.residue.whereAt _ _ d) (fun _ _ p => hidden p)
    ((forestForm C E₁).table_alt _) (B.table_alt _)

end
end NR15.Root.Pivot
