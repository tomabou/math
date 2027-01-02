import NR53.TieLabMidOriginal
import NR53.TieLabSparsePass
import NR53.TieLabLocalPairing

/-! A compact list of active pivots and coefficients for the saved trial rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Transit
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Postorder Postorder.Split Contacts.Remap NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {n k o m b R t q : ℕ}
  {κ κ' : Replace.Packet F} {cuts : Postorder.Split.Table} {pos labels : Mem ℕ}
  {β : Spin.Structure (Fin n)} {P π σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K C G D : Matrix (Fin n) (Fin n) F} {i j : Fin n}
  {x y : Fin n → F} {f g : Grid F} {op : Sparse.Diagonal F}
  {ι : Type*} {δ : ℝ} {T : ι → ℝ} {h : Bool}

abbrev Moves (F : Type) := (ℕ × ℕ) × Mem ℕ × Grid F

def axisRow (n : ℕ) (f : Grid F) (k : ℕ) : Fin n → F := fun i => f k i.val

def act (u : Moves F) (R : ℕ) (h : Bool) (k : ℕ) (f : Grid F) :=
  rectangle R u.1.1 fun b i =>
    f b i + (if h then 0 - u.2.2 k i else u.2.2 k i) * f b (u.2.1 k)

def part (u : Moves F) (R : ℕ) (h : Bool) (m : ℕ) (f : Grid F) :=
  scan f (fun k => act u R h (Sparse.turnAt h m k))

def applyMoves (u : Moves F) (R : ℕ) (h : Bool) (f : Grid F) :=
  part u R h u.1.2 f u.1.2

structure Acts (u : Moves F) (A : ℕ → Matrix (Fin n) (Fin n) F) : Prop where
  width : u.1.1 = n
  start : A 0 = 1
  change : ∀ k < u.1.2, ∃ i : Fin n, u.2.1 k = i.val ∧ axisRow n u.2.2 k i = 0 ∧
    A (k+1) = A k * changeAt i (axisRow n u.2.2 k)

def RunsAs (u : Moves F) (K : Matrix (Fin n) (Fin n) F) :=
  ∃ A, Acts u A ∧ A u.1.2 = K

def reindex (n R : ℕ) (op : Sparse.Diagonal F) (f : Grid F) :=
  rectangle R n fun b i => (op i).2.1 * f b i + (op i).2.2 * f b (op i).1

theorem reindex_row (u : ∀ i, Line op G i) (g : b < R) :
    axisRow n (reindex n R op f) b = G *ᵥ axisRow n f b := by
  funext i
  obtain ⟨j,y,t⟩ := u i
  have v : G i = (op i.val).2.1 • axis F i + (op i.val).2.2 • axis F j := funext t
  change reindex n R op f b i.val = G i ⬝ᵥ axisRow n f b
  rw [reindex,rectangle_in _ g i.isLt,y,v,add_dotProduct,smul_dotProduct,smul_dotProduct,
    axis_dot,axis_dot]
  rfl

/-! Read each coefficient locally and move all stored rows by the indicated shear. -/
section
variable {u : Moves F} {A : ℕ → Matrix (Fin n) (Fin n) F}

section

theorem act_row (w : u.1.1 = n) (y : u.2.1 k = i.val) (g : b < R) :
    axisRow n (act u R h k f) b =
      changeAt i (if h then -axisRow n u.2.2 k else axisRow n u.2.2 k) *ᵥ axisRow n f b := by
  rw [changeAt,Matrix.add_mulVec,Matrix.one_mulVec,outer_action]
  change _ = _ + (axis F i ⬝ᵥ axisRow n f b) • _
  rw [axis_dot]
  funext j
  rw [axisRow,act,w,rectangle_in _ g j.isLt,y]
  cases h <;> simp [axisRow,mul_comm]

namespace Acts
variable (a : Acts u A)
include a

theorem slot (z : k < u.1.2) (g : b < R) (f : Grid F) :
    A (k+1) *ᵥ axisRow n f b = A k *ᵥ axisRow n (act u R false k f) b := by
  obtain ⟨i,y,_,v⟩ := a.change k z
  rw [v,← Matrix.mulVec_mulVec,act_row a.width y g]
  rfl

theorem undo (z : k < u.1.2) (g : b < R) (f : Grid F) :
    A (k+1) *ᵥ axisRow n (act u R true k f) b = A k *ᵥ axisRow n f b := by
  obtain ⟨i,y,l,v⟩ := a.change k z
  rw [v,act_row a.width y g,Matrix.mulVec_mulVec]
  have j : (-axisRow n u.2.2 k) i = 0 := by simp [l]
  simp only [ite_true,Matrix.mul_assoc,change_comp _ _ j,
    add_neg_cancel,change_zero,Matrix.mul_one]

theorem unit (e : m ≤ u.1.2) : IsUnit (A m) := by
  induction m with
  | zero => rw [a.start];exact isUnit_one
  | succ k ih =>
    obtain ⟨_,_,l,v⟩ := a.change k e
    rw [v];exact (ih (Nat.le_of_succ_le e)).mul (change_unit l)

end Acts

end

/-! Compute either action in the needed order, using the inverse shears for the return. -/
section

theorem reverse (u : Moves F) (R m : ℕ) (f : Grid F) (k : ℕ) :
    part u R false (m+1) f (k+1) =
    part u R false m (act u R false m f) k := by
  induction k with
  | zero =>
    simp [part,scan,Sparse.turnAt]
  | succ k ih =>
    change act u R false (Sparse.turnAt false (m+1) (k+1)) (part u R false (m+1) f (k+1)) = _
    rw [ih]
    have e : Sparse.turnAt false (m+1) (k+1) = Sparse.turnAt false m k := by
      simp [Sparse.turnAt];omega
    rw [e];rfl

namespace Acts
variable (a : Acts u A)
include a

theorem direct (e : m ≤ u.1.2) (g : b < R) :
    axisRow n (part u R false m f m) b = A m *ᵥ axisRow n f b := by
  induction m generalizing f with
  | zero => rw [a.start,Matrix.one_mulVec];rfl
  | succ m ih =>
    rw [reverse,ih (Nat.le_of_succ_le e),a.slot e g]

theorem inverse (e : m ≤ u.1.2) (g : b < R) :
    A m *ᵥ axisRow n (part u R true t f m) b = axisRow n f b := by
  induction m with
  | zero => rw [a.start,Matrix.one_mulVec];rfl
  | succ m ih =>
    change A (m+1) *ᵥ axisRow n (act u R true m (part u R true t f m)) b = _
    rw [a.undo e g,ih (Nat.le_of_succ_le e)]

end Acts

end

end

/-! Reposition all pending trial vectors through the two tape maps and the actual pair operations. -/
section
variable {u v : Moves F}

def transfer (R : ℕ) (u v : Moves F) (op : Sparse.Diagonal F) (f : Grid F) :=
  applyMoves v R true (reindex u.1.1 R op (applyMoves u R false f))

theorem moved (a : RunsAs u K) (c : RunsAs v C) (p : ∀ i, Line op G i)
    (e : C * D = G * K) (g : b < R) :
    axisRow n (transfer R u v op f) b = D *ᵥ axisRow n f b := by
  obtain ⟨A,l,rfl⟩ := a
  obtain ⟨B,s,rfl⟩ := c
  apply Matrix.mulVec_injective_iff_isUnit.mpr (s.unit le_rfl)
  rw [transfer,applyMoves,s.inverse le_rfl g,l.width,reindex_row p g,applyMoves,
    l.direct le_rfl g,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,e]

theorem transported [NeZero n] (a : RunsAs u (Retie.dual (Old.basis n κ κ.1)))
    (c : RunsAs v (Retie.dual (Old.basis n κ' κ'.1))) (p : ∀ i, Line op G i)
    (e : Pulls D (Old.basis n κ' κ'.1) (Gauge.relabel (Old.basis n κ κ.1) G)) (g : b < R) :
    axisRow n (transfer R u v op f) b = D *ᵥ axisRow n f b :=
  moved a c p (Forest.duality e) g

end

end NR53.Repair.Actual.Middle.Transit
