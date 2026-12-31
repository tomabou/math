import NR53.WideLabCircuitTileRate

/-! The active block of the accumulated map is directly readable from the local row table. Unused and mandatory positions stay fixed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}
variable {d : Desk F} {w₀ : J → Desk F}
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}
open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}

section

theorem incl_dot (u : Fin n ↪ Fin m) (x : Fin m → F) (y : Fin n → F) :
    x ⬝ᵥ incl F u y = (fun i => x (u i)) ⬝ᵥ y := by
  rw [Crop.incl,Matrix.toLin'_apply,dotProduct_mulVec]
  refine congrArg (· ⬝ᵥ y) ?_
  ext j
  change x ⬝ᵥ axis F (u j) = x (u j)
  exact dot_axis _ _

def Desk.active (d : Desk F) (i : ℕ) :=
  decide (i < d.width) && d.marked i

def Desk.trans (d : Desk F) (i j : ℕ) :=
  if d.active i && decide (j < d.width) then line (d.log.leaf (d.item i)) i j
  else if j = i then 1 else 0

namespace Closing
variable (h₀ : Closing d e B D k σ H)
include h₀

theorem active (i : Fin (span n)) :
    d.active i.val = true ↔ ∃ g, i ∈ footprintAt B g := by
  rw [Desk.active,Bool.and_eq_true,decide_eq_true_eq,h₀.width]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨g,v⟩ := (h₀.applies ⟨i.val,a⟩).mp b
    exact ⟨g,⟨_,v,rfl⟩⟩
  rintro ⟨g,⟨i,v,rfl⟩⟩
  exact ⟨i.isLt,h₀.yes v⟩

theorem trans (t : CutList l₀) (i j : Fin (span n)) :
    d.trans i.val j.val = (middleStep D l₀).transfer (axis F i) j := by
  by_cases a : d.active i.val = true
  · obtain ⟨g,⟨i,v,rfl⟩⟩ := (h₀.active _).mp a
    rw [h₀.middle_axis t _ v,Desk.trans,a,Bool.true_and,h₀.width]
    by_cases b : j ∈ Set.range (original n)
    · obtain ⟨j,rfl⟩ := b
      rw [ite_eq_left (decide_eq_true ((original_at _).mp ⟨j,rfl⟩))]
      change line (d.log.leaf (d.item i.val)) i.val j.val = _
      rw [h₀.owned _ _ v,(h₀.stored.localData g).line_at v]
      exact (congrFun (take_incl (original n) _) j).symm
    have m : j.val ≠ (original n i).val :=
      fun r => b ⟨i,(Fin.ext r).symm⟩
    simp [(original_at _).not.mp b,m,incl_zero b]
  have h : ∀ g, i ∉ footprintAt B g := fun g v => a ((h₀.active _).mpr ⟨g,v⟩)
  rw [(h₀.unused h l₀).1]
  simp [Desk.trans,a,axis,Pi.single_apply,Fin.ext_iff]

end Closing

end

/-! The left update uses one global product on the row side. Each right update uses the local keys, so no bound on the total number of changed column coordinates is needed. -/
section

abbrev Flank (F : Type) := (Desk F × Flip.Board F) × Ids
abbrev Refinement (F : Type) := Flank F × Grid F

def flank (d : Desk F) (b : Flip.Board F) : Flank F :=
  ((d,b),enumerate b.2.1 b.1)

namespace Flank
variable (x : Flank F)

def source := x.1.2
def desk := x.1.1
def list := x.2
def depth := x.list.1 + 1
def width := x.source.1 + x.depth

def panel : Job F :=
  ((x.depth,x.list.1),
    rectangle x.depth x.list.1 (fun i j => x.desk.trans (x.list.2 i) (x.list.2 j)),
    rectangle x.list.1 x.width (fun i j => Flip.cell x.source (x.list.2 i) j))
def left := wide x.panel x.width
def ready : Refinement F := (x,x.left)

def rate (δ : ℝ) := WideChoice.tariff (9/4+δ) x.depth x.width

end Flank

namespace Refinement
variable (x : Refinement F)

def cells := x.1.desk.log.list
def job (j : ℕ) : Tile F := ((x.1.desk.log.leaf j,x.1.list.1),x.2)

def bills (δ : ℝ) := ∑ i ∈ range x.cells.1, (x.job (x.cells.2 i)).labor (9/4+δ)
def blankSheet : Sheet F := (fun _ => 0,fun _ _ _ => 0)
def all : Mem (Sheet F) := index x.cells blankSheet (fun j => (x.job j).sheet)

def entry (a : Mem (Sheet F)) (i j : ℕ) :=
  let g := x.1.desk.item j
  if x.1.desk.active j then x.2 i j + (x.job g).get (a g) i j else x.2 i j

def post :=
  rectangle x.1.list.1 x.1.source.1 (x.entry x.all)

def output : Flip.Board F :=
  (x.1.source.1,x.1.source.2.1,Flip.writeRows x.1.list.2 x.post x.1.list.1)

end Refinement

end

/-! The sparse list of row addresses suffices because the aggregate one-particle map preserves its side on every basis input. -/
section
variable {y₀ : Flank F} {u₀ : Refinement F} {Y₁ : J → Flank F}
  {a₀ : J → Refinement F} {δ : ℝ}

structure Plated (x : Flank F) (n : ℕ) (c : Fin n → Bool) (H : Form F (Fin n → F)) : Prop where
  repr : Flip.Encodes x.source (physical H) c
  rows : Lists x.source.2.1 n x.list

theorem launched {c : Fin n → Bool} (d : Desk F)
    (a : Flip.Encodes board (physical A) c) :
    Plated (flank d board) n c A :=
  ⟨a,by
    change Lists board.2.1 n (enumerate board.2.1 board.1)
    rw [a.size]
    exact enumerate_spec ..⟩

theorem Plated.listed {c : Fin n → Bool} (h : Plated y₀ n c A) :
    Listed y₀.list {i | c i} := by
  rw [listed_iff]
  refine ⟨fun i m => ?_,fun x t => ?_,h.rows.inject⟩
  · obtain ⟨d,a⟩ := h.rows.valid i m
    exact ⟨⟨_,d⟩,(h.repr.color _).symm.trans a,rfl⟩
  exact h.rows.all x.val x.isLt ((h.repr.color _).trans t)

theorem left_eq (h : Plated y₀ (span n) (stageColor y₀.desk.screen B D) M₀)
    (u : Closing y₀.desk e B D k σ H) (t : CutList l₀)
    (a : i₁ < y₀.list.1) (b : y₀.list.2 i₁ = y₁.val) (j : Fin (span n)) :
    y₀.left i₁ j.val = ((middleStep D l₀).transfer (axis F y₁) ᵥ* physical M₀) j := by
  have f : i₁ < y₀.depth := a.trans_le (Nat.le_succ _)
  have g : j.val < y₀.width := (j.isLt.trans_eq h.repr.size.symm).trans_le (Nat.le_add_right ..)
  have c : stageColor y₀.desk.screen B D y₁ = true := by
    rw [← h.repr.color,← b]
    exact (h.rows.valid _ a).2
  simp only [Flank.left,Flank.panel,wide,rectangle_in _ f g,dot,vecMul,dotProduct]
  let r := (middleStep D l₀).transfer (axis F y₁)
  refine Eq.trans ?_ (SparseMap.sparse_sum h.listed (fun i => r i * physical M₀ i j)
    ?_ (fun i => y₀.desk.trans y₁.val i * Flip.cell y₀.source i j.val) ?_)
  · apply sum_congr rfl
    intro i _
    rw [rectangle_in _ f i.isLt,rectangle_in _ i.isLt g,b]
  · intro i v
    have d : r i = 0 := by
      by_contra z
      exact v (((u.middle_preserves t.nodup).rows _ _ z).symm.trans c)
    rw [d,zero_mul]
  intro i _
  rw [u.trans t,h.repr.read]

/-! After the right corrections are scattered, every requested row is exactly the row of the delayed congruence. -/
theorem Refinement.at_cell (u : Closing u₀.1.desk e B D k σ H) (g : V) :
    u₀.all (B.axis g).val = (u₀.job (B.axis g).val).sheet := by
  refine steps_at u₀.cells blankSheet (fun j => (u₀.job j).sheet) _ _ ?_
  exact u.stored.roots.member g

theorem right_eq (h : Plated y₀ (span n) (stageColor y₀.desk.screen B D) M₀)
    (u : Closing y₀.desk e B D k σ H) (t : CutList l₀)
    (a : i₁ < y₀.list.1) (b : y₀.list.2 i₁ = y₁.val) (j : Fin (span n)) :
    y₀.ready.entry y₀.ready.all i₁ j.val = physical ((middleStep D l₀).add M₀) y₁ j := by
  let q := (middleStep D l₀).transfer
  let y := q (axis F y₁) ᵥ* physical M₀
  have f (w : Fin (span n)) : y₀.left i₁ w.val = y w := left_eq h u t a b w
  rw [Circuit.Part.relabel (Q:=middleStep D l₀) (linear_only _ _),dotProduct_mulVec]
  dsimp only [Refinement.entry,Flank.ready]
  by_cases z : y₀.desk.active j.val = true
  · rw [ite_eq_left z]
    obtain ⟨g,⟨j,m,rfl⟩⟩ := (u.active j).mp z
    rw [u.middle_axis t g m,incl_dot]
    let x := y₀.ready.job (B.axis g).val
    have w : y₀.desk.item (original n j).val = (B.axis g).val := u.owned g j m
    have s : y₀.ready.all (B.axis g).val = x.sheet :=
      Refinement.at_cell (u₀:=y₀.ready) u g
    dsimp only [Flank.ready] at s
    rw [w,s]
    exact Tile.right (x:=x) (u.stored.localData g) m a
      (fun i => y (original n i)) (fun i => f (original n i))
  rw [ite_eq_right z,(u.unused (fun g m => z ((u.active _).mpr ⟨g,m⟩)) l₀).1,dot_axis]
  exact f j

theorem finished (h : Plated y₀ (span n) (stageColor y₀.desk.screen B D) M₀)
    (u : Closing y₀.desk e B D k σ H) (t : CutList l₀) :
    Flip.Encodes y₀.ready.output (physical ((middleStep D l₀).add M₀))
      (stageColor y₀.desk.screen B D) := by
  refine ⟨h.repr.size,h.repr.color,?_,Form.table_alt _ _,(u.middle_preserves t.nodup).add
    h.repr.graded⟩
  intro i j v
  obtain ⟨q,g,s⟩ := h.rows.all i.val i.isLt ((h.repr.color _).trans v)
  change Flip.writeRows y₀.list.2 y₀.ready.post y₀.list.1 i.val j.val = _
  rw [← s,Flip.writes _ h.rows.inject _ g]
  have r := j.isLt.trans_eq h.repr.size.symm
  exact (rectangle_in _ g r).trans (right_eq h u t g s j)

end

end Ledger

end NR53.Wedge.Spin.Deferred
