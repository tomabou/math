import NR53.PrintFixed
import NR15.Roll.Blocks

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Shell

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
variable {x : Wave F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}

open NR15.Root.Needles
variable {L : Hull.Layers} {M : ℕ}
local notation "χ₀" => Bands.colors n b₀
local notation "low₀" => Slice.heavy n κ b₀ (sort N H a)
local notation "high₀" => Slice.heavy n κ b₀ (sort N H b)
local notation "mid₀" => fun k => low₀ k ∧ ¬ high₀ k
local notation "zone" => Old.area n κ
local notation "sizeAt" => fun t => Finset.card (Bands.rows (χ₀) (zone t))
local notation "tip₀" => Hull.stop L
local notation "index₀" => Hull.block L

variable {V₁ : Grid F}
local notation "lit₀" => tags (scaleAt n κ b₀ D (sort N H a))
local notation "lit₁" => tags (scaleAt n κ b₀ D (sort N H b))
local notation "dusk" => overOnly (Prod.fst κ) (lit₀) (lit₁)

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ h₀ M₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}


open NR15.Root.Carve
variable {q₁ : ℕ} {q₀ : ι → ℕ}

omit [NeZero n]

theorem paid_blocks (δ₀ : 0 < δ)
    (v : ∀ i, Qualified (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i))
    (bs : Budget S)
    (s : ∀ i, Slice.price δ (N₀ i) (H₀ i) (M₀ i) ≤ S i)
    (k : ℕ) (V : ι → Grid F) (q₀ : ι → ℕ)
    (r : ∀ i, q₀ i ≤ H₀ i*H₀ i)
    (b : ∀ i, (n₀ i : ℝ) ≤ S i ∧ (q₀ i : ℝ) ≤ S i ∧ (n₀ i : ℝ) * q₀ i ≤ S i) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),k₀ i,q₀ i)) (fun i => blocks (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (a₀ i)
        (f i) (p i) (l₀ i) k (q₀ i) (V i)) S := by
  induction k generalizing V q₀ with
  | zero => exact Paid.input.fst.snd
  | succ k ih =>
    let A := fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),k₀ i,q₀ i)
    have x := Paid.input (F:=F) (a:=A) (T:=S)
    have n := x.fst.fst.fst.fst
    have q := x.snd.snd
    have w := n.pair q
    have md := (q.pair n).seq ((Phys.Bands.Level.Print.cost_min .left .right).paid _ bs)
    have L := (x.fst.pair (x.snd.fst.pair md)).seq ((paid_across δ₀ v
      (q₀:=fun i => min (q₀ i) (n₀ i)) (fun _ => min_le_right ..)
      (fun i => (min_le_left ..).trans (r i)) V).mono s)
    have t := (q.pair n).seq ((Fixed.dec .left .right).paid _ bs)
    have pa : Fixed F (fun x : (((ℕ × ℕ) × Grid F) × ℕ) × ℕ =>
        x.1.1.2 x.1.2 (x.2+x.1.1.1.1)) := by circuit
    have D := (w.pair x.fst.snd).seq (Fixed.left.fst.payRect Fixed.left.snd pa _ bs b)
    have e (i) : (n₀ i : ℝ) ≤ S i ∧ ((q₀ i - n₀ i : ℕ) : ℝ) ≤ S i ∧
        (n₀ i : ℝ) * ((q₀ i - n₀ i : ℕ) : ℝ) ≤ S i := by
      have z := Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le (q₀ i) (n₀ i))
      exact ⟨(b i).1,z.trans (b i).2.1,(mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)).trans (b i).2.2⟩
    have R := ((x.fst.fst.pair D).pair (x.snd.fst.pair t)).seq
      (ih (fun i => dropLeft (n₀ i) (q₀ i) (V i)) (fun i => q₀ i - n₀ i)
        (fun i => (Nat.sub_le ..).trans (r i)) e)
    have pb : Fixed F (fun x : (((ℕ × ℕ) × Grid F × Grid F) × ℕ) × ℕ =>
        if x.2 < x.1.1.1.1 then x.1.1.2.1 x.1.2 x.2
        else x.1.1.2.2 x.1.2 (x.2-x.1.1.1.1)) := by circuit
    exact (w.pair (L.pair R)).seq (Fixed.left.fst.payRect Fixed.left.snd pb _ bs b)


end NR15.Root.Shell
