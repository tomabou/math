import NR15.Root.MdThinRows
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Thin
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

variable {X Y : Grid F} {j₀ : ℕ} {M : ℕ}

open NR15.Root.Tidy
variable {b₀ m₀ : Mem Bool} {L : Hull.Layers}
local notation "pick₀" => unmarked n κ μ b₀ N H a
local notation "χ₀" => fun i : Fin n => b₀ i.val

local notation "U₀" => chain (Reel.step n κ) (pick₀) (Prod.fst κ)
variable {pick : ℕ → Prop}
omit [NeZero n]

namespace Ready
variable (v₀ : Ready n N H a M d κ D p₀ b₀ m₀)
include v₀

theorem bound (δ : ℝ) :
    let t := Price δ N H a M d
    let m₁ := (enumerate m₀ n).1
    1 ≤ t ∧ (n:ℝ) ≤ t ∧ (m₁:ℝ) ≤ t ∧ (n:ℝ)*m₁ ≤ t := by
  have e := v₀.exact.estimate δ 0
  have b : Slice.tally δ N H (2*H*M) ≤ Price δ N H a M d :=
    le_add_of_nonneg_right (by unfold budget; positivity)
  have z := (base_nat e.cols).trans (e.high.base_time.trans b)
  have q : budget N d (H*H) (4*a+14) ≤ Price δ N H a M d :=
    le_add_of_nonneg_left (zero_le_one.trans e.high.one)
  obtain ⟨f,w,g⟩ := v₀
  refine ⟨e.high.one.trans b,z,(Nat.cast_le.mpr ((Compact.built _ _).bound)).trans z,?_⟩
  apply le_trans _ q
  apply le_trans _ (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ ↑(H*H)+1))
  refine mul_le_mul (Nat.cast_le.mpr w.cols) ?_ (by positivity) (by positivity)
  exact le_trans ((Nat.cast_le.mpr g).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr (show 1 ≤ 4*a+14 by omega)))) (le_add_of_nonneg_right (by positivity))

end Ready

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ M₀ : ι → ℕ} {l₀ g : ι → Mem Bool}
abbrev Rect (F : Type) := Flip.Board F × Ids
abbrev GridArg (F : Type) := Ids × ℕ × Grid F

theorem paid_gathered (δ : ℝ)
    (v : ∀ i, Ready (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (enumerate (g i) (n₀ i)).1 (a₀ i)
      (f i) (p i) (l₀ i) (g i))
    (V : ι → Grid F) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),g i)) (fun i => gathered (n₀ i) (N₀ i) (H₀ i) (k₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (g i) (V i)) (fun i => Ready.Price δ (N₀ i) (H₀ i) (k₀ i) (M₀ i) (enumerate (g i) (n₀ i)).1) := by
  let A := fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
    (V i),g i)
  let J := fun i => enumerate (g i) (n₀ i)
  let T := fun i => Ready.Price δ (N₀ i) (H₀ i) (k₀ i) (M₀ i) (J i).1
  let X := fun i => screenAt (n₀ i) (l₀ i) (J i) (V i)
  have b (i) := (v i).bound δ
  have z : Budget T := fun i => (b i).1
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have q : Fixed F (fun x : (ℕ × Mem Bool) × ℕ => x.1.2 x.2) := by circuit
  have w := x.fst.fst.fst.fst
  have a := (w.pair x.snd).seq (Fixed.left.enumerate q _ z (fun i => (b i).2.1))
  have r := (w.pair (x.fst.fst.snd.fst.pair x.fst.snd)).pair a
  have y := Fixed.var (F:=F) (X:=(Rect F × ℕ) × ℕ)
  have p₁ := Flip.fixed_cell y.fst.fst.fst (y.fst.fst.snd.snd.get y.snd) y.fst.snd
  have p₂ := r.seq (Fixed.left.fst.payRect Fixed.right.fst p₁ _ z
    (fun i => (b i).2))
  have p₃ := ((x.fst.fst.pair p₂).pair (x.snd.pair a.fst)).seq (paid_trace δ v X)
  have f₀ : Fixed F (fun x : (GridArg F × ℕ) × ℕ =>
    x.1.1.2.2 x.2 x.1.2) := by circuit
  have p₄ := (a.pair (w.pair p₃)).seq
    (Fixed.left.fst.payRect Fixed.right.fst f₀ _ z
      (fun i => ⟨(b i).2.2.1,(b i).2.1,(mul_comm _ _).trans_le (b i).2.2.2⟩))
  exact (a.pair p₄).seq (Flip.paid_write _ z (fun i => (b i).2.2.1))

end NR15.Root.Thin
