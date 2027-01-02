import NR15.Root.MdPreview
import NR15.Root.MdRanges
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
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
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


local notation "loc" => address n L p₀

variable {p : Fin n}

open NR53.Nested
variable {b₀ : Mem Bool} {R : Grid F}

open NR15.Flag

def tally (δ : ℝ) (N H s : ℕ) :=
  ((logFactor N+1:ℕ):ℝ)*Panel.fee δ H s N + ((H*H:ℕ):ℝ)*rate N

structure Fit (δ : ℝ) (x : Step F) (N H s : ℕ) : Prop where
  pictured : Picture x H s
  span : 2*(pack x).span ≤ N
  dim : H*H ≤ N

namespace Fit
variable {y : Step F} (g : Fit δ y N H s)
include g

theorem expense : cost δ y H s ≤ tally δ N H s := by
  let z := pack y
  have l : 2*z.span ≤ N := g.span
  have v : max (H*H) z.span ≤ N := max_le g.dim (by omega)
  have m := logFactor_mono l
  change ((logFactor (2*z.span)+1:ℕ):ℝ) * Panel.fee δ H s (max (H*H) z.span) ≤ _
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (zero_le_one.trans (line_one _))))
  unfold Panel.fee
  gcongr

theorem allow : ((H*H:ℕ):ℝ)*rate N ≤ tally δ N H s := by
  unfold tally Panel.fee
  exact le_add_of_nonneg_left (by positivity)

theorem high : 1 ≤ H*H := by
  have v : 2 ≤ H := g.pictured.cap.big
  exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))

theorem base_time : base N ≤ tally δ N H s :=
  (le_mul_of_one_le_right (zero_le_one.trans (one_base N))
    (Nat.one_le_cast.mpr (logFactor_pos _))).trans ((le_mul_of_one_le_left
      (zero_le_one.trans (line_one _)) (Nat.one_le_cast.mpr g.high)).trans g.allow)

theorem one : 1 ≤ tally δ N H s := (one_base _).trans g.base_time

theorem pay (r : d ≤ H*H) (u : a ≤ N) : (d:ℝ) * (↑(a+1:ℕ):ℝ) ≤ tally δ N H s := by
  refine le_trans ?_ g.allow
  apply mul_le_mul (Nat.cast_le.mpr r) _ (by positivity) (by positivity)
  exact (show ((a+1:ℕ):ℝ) ≤ base N by unfold base;push_cast;gcongr).trans
    (le_mul_of_one_le_right (zero_le_one.trans (one_base _)) (Nat.one_le_cast.mpr (logFactor_pos _)))

theorem room (r : d ≤ H*H) (u : a ≤ N) : Match.Room a d (tally δ N H s) :=
  ⟨(base_nat u).trans g.base_time,(base_nat (r.trans g.dim)).trans g.base_time,
   (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _)) (Nat.cast_nonneg _)).trans
    (g.pay r u)⟩

end Fit

def showAll (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m b : Mem Bool) (V : Grid F) :=
  lookup n κ p₀ (intervals κ.1 D m) b V

abbrev Task (F : Type) := (ℕ × Table F) × (Mem Bool × Grid F)

def frame (x : Task F) : Step F :=
  (x.1.1,compressed x.1.1 x.1.2.1.1 x.1.2.1.2.1 x.1.2.1.2.2 x.1.2.2,x.2)

theorem paid_all
    (δ₀ : 0 < δ) (a : ι → Task F × ℕ) (N H s : ι → ℕ)
    (b : ∀ i, (a i).2 = H i)
    (v : ∀ i, Fit δ (frame (a i).1) (N i) (H i) (s i))
    (u : ∀ i, (a i).1.1.2.1.1.1 ≤ N i) (r : ∀ i, (a i).1.1.2.1.2.1.1 ≤ H i * H i) :
    Paid F a (fun i => showAll (a i).1.1.1 (a i).1.1.2.1.1
      (a i).1.1.2.1.2.1 (a i).1.1.2.1.2.2 (a i).1.1.2.2 (a i).1.2.1 (a i).1.2.2)
      (fun i => tally δ (N i) (H i) (s i)) := by
  let T := fun i => tally δ (N i) (H i) (s i)
  have q : Budget T := fun i => (v i).one
  have d (i) : (a i).1.1.1 ≤ N i := by
    have q : (a i).1.1.1 ≤ (pack (frame (a i).1)).span := Nat.le_add_right _ _
    have t := (v i).span
    omega
  have e (i) := (v i).room (r i) (d i)
  have w (i) := (e i).1
  have p (i) := (v i).pay (r i) (u i)
  have y := Paid.input (F:=F) (a:=a) (T:=T)
  have z := y.fst.fst
  have g := z.seq (paid_compressed _ q p e)
  have t := z.snd.fst
  have l := (t.fst.fst.pair (t.snd.fst.pair z.snd.snd)).seq (paid_intervals _ q p)
  have A : Paid F a (fun i => frame (a i).1) T := z.fst.pair (g.pair y.fst.snd)
  have s₀ := (A.pair y.snd).seq (paid_shots (fun i => (frame (a i).1,(a i).2))
    s q w δ₀ (fun i => by dsimp;rw [b];exact (v i).pictured)
      (fun i => by dsimp;rw [b];exact (v i).expense))
  have k := (z.fst.pair (t.fst.pair (t.snd.snd.pair l))).pair s₀
  have B := (y.fst.snd.fst.pair z.fst).seq (Compact.pay_build _ q w)
  refine ((k.pair g).pair B).seq (paid_table _ N d ?_ q w ?_)
  · intro i
    exact ((Compact.built _ _).bound.trans (r i)).trans (v i).dim
  intro i
  refine le_trans ?_ (v i).allow
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.le_of_add_right_le ((Nat.le_succ _).trans (v i).pictured.tall))) (zero_le_one.trans (line_one _))

end NR15.Root.Slice
