import NR15.Flag.GlassBasis
import NR53.PrefixRefill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Branched.Restart NR53.Phys
variable {p d₀ : ℕ} {S S₀ : Selection d₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {u₀ : ℕ → Set (Fin n) → Wedge.Form F (Fin n → F) → Prop}

open NR15.Root
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Desk F} {z₀ : Mid.Shelf F}
    {a : Mem ℕ} {V U₀ : Grid F} {b : Addr} {m₀ : Mem F}

open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR15.Reel NR15.Filtered Matrix
variable [NeZero n] {K : Matrix (Fin n) (Fin n) F}

open NR53.Front NR53.Branched.Rescan
variable {f : Fin n → Fin n} {G : Fin n → FamilyOut F (Fin n)}

theorem position (y : Refill.File F) (i o : ℕ) :
    savedName (y.cell i o).2.2 (y.cell i o).1 0 = y.root i := by
  induction o with
  | zero => rfl
  | succ o ih =>
    change savedName (y.write i o (y.cell i o)).2.2 (y.write i o (y.cell i o)).1 _ = _
    rw [File.write]
    split
    · simp only [Pile.add,savedName,Nat.zero_ne_add_one,ite_false,store]
      simpa [savedName,apply_ite] using ih
    exact ih

namespace Deck
variable (h : Unlit.Expanded e X.file c r τ Q A₀ A f G)
include h

theorem pin : currentPin n X.start = f := by
  funext i
  have v : X.start.1.1.1.1.2.1 i.val < n := (h.head i).trans_lt (f i).isLt
  rw [currentPin,dite_eq_left v]
  exact Fin.ext (h.head i)

theorem proper : Middle.Proper n X.start := by
  intro i
  rw [pin h]
  exact h.head i

theorem time : evalAt n X.start.1.1.1.2 = τ := h.price

theorem tower : piles n X.start = X.file.pile n X.file.count := h.decode

theorem leaves : leafPrice n X.start = origins X.file n := by
  rw [leafPrice,pin h,tower h,time h]
  exact funext (fun i => (h.past i).2.symm)

theorem anchor : Veil.Anchored r X.start := by
  intro i
  change savedName (X.file.towers i.val) (X.file.heads i.val) 0 = _
  rw [h.tower,File.heads,tab_in _ _ (i.isLt.trans_eq h.size.symm),h.line,File.pile,
    position,h.label]

theorem sums : Veil.Sums (piles n X.start) :=
  fun i => sums_towers _ (i.isLt.trans_eq h.size.symm)

theorem roots (a : Alt K) (u : Graded K (rowBits n X.file.rows) Bool.not)
    (j : Function.Injective (mat A₀)) (x : Uncut.change K (mat A₀) = topForm A A₀) :
    Roots r f (rowBits n X.file.rows) τ (piles n X.start) K (mat A₀) := by
  rw [tower h]
  refine ⟨h.fixed,a,u,j,?_,fun i t => ⟨G i,(h.part i t).shelf⟩,fun i => (h.past i).1,?_⟩
  · rw [x]
    exact fun i t => (h.part i t).tree
  intro i
  apply Fin.ext
  change (τ (f i) % 2).toNat = (τ i % 2).toNat
  rw [(h.part _ (h.fixed i)).tint i rfl]

omit h in
theorem side (X : Desk F) : shade n X.start = rowBits n X.file.rows :=
  Restart.side_eq _ _

theorem rect (a : Alt K) (u : Graded K (rowBits n X.file.rows) Bool.not)
    (b₀ : Match.Lined (rowBits n X.file.rows) K U₀) :
    Rect X.start U₀ K := by
  refine ⟨a,by rw [side];exact u,fun i j l => b₀ i j ?_⟩
  exact decide_eq_true l

end Deck

end NR15.Flag.Glass
