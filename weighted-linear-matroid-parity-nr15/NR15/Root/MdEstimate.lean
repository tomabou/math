import NR15.Root.MdGaze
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

variable {V₀ : Grid F} {m₀ : Mem Bool}

structure Estimate (δ : ℝ) (n N H s : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b m u : Mem Bool) (V : Grid F) : Prop where
  ok : Safe n N κ D p₀ b m
  rank : Compact.Size b n ≤ H*H
  count : D.1 ≤ H*H
  high : Fit δ (n,compressed n κ D p₀ u,b,V) N H s

omit [NeZero n] in
theorem Estimate.cols (v : Estimate δ n N H s κ D p₀ b₀ m m₀ V₀) : n ≤ N :=
  v.ok.within.width

omit [NeZero n] in
theorem Estimate.length (v : Estimate δ n N H s κ D p₀ b₀ m m₀ V₀) : κ.1 ≤ N :=
  v.ok.within.count

abbrev Window (F : Type) := Recipe F × Mem Bool × Grid F × ℕ

def input (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (b m u : Mem Bool) (R V : Grid F) (H : ℕ) : Window F :=
  (surveyCode n κ D p₀ b m R,u,V,H)

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ s₀ : ι → ℕ} {l₀ u₀ m₁ : ι → Mem Bool} {V₁ : ι → Grid F}

theorem paid_observe (δ₀ : 0 < δ)
    (z : ∀ i, Estimate δ (n₀ i) (N₀ i) (H₀ i) (s₀ i) (a₀ i) (f i) (p i)
      (l₀ i) (m₁ i) (u₀ i) (V₁ i)) (R₁ : ι → Grid F) :
    Paid F (fun i => input (n₀ i) (a₀ i) (f i) (p i) (l₀ i) (m₁ i) (u₀ i)
      (R₁ i) (V₁ i) (H₀ i))
      (fun i => observe (n₀ i) (a₀ i) (f i) (p i) (l₀ i) (m₁ i) (u₀ i) (R₁ i) (V₁ i))
      (fun i => tally δ (N₀ i) (H₀ i) (s₀ i)) := by
  let A := fun i => input (n₀ i) (a₀ i) (f i) (p i) (l₀ i) (m₁ i) (u₀ i) (R₁ i) (V₁ i) (H₀ i)
  let B : ι → Task F × ℕ := fun i =>
    ((((n₀ i),((a₀ i),(f i),(p i)),u₀ i),l₀ i,V₁ i),H₀ i)
  let T := fun i => tally δ (N₀ i) (H₀ i) (s₀ i)
  have b : Budget T := fun i => (z i).high.one
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have w : Paid F A B T := ((x.fst.fst.fst.pair
    (x.fst.fst.snd.fst.pair x.snd.fst)).pair (x.fst.snd.fst.pair x.snd.snd.fst)).pair x.snd.snd.snd
  have k := x.fst.seq (paid_process (fun i => (z i).ok) R₁ b
    (fun i => (z i).high.pay (z i).count le_rfl))
  have v := w.seq (paid_all δ₀ B N₀ H₀ s₀ (fun _ => rfl)
    (fun i => (z i).high) (fun i => (z i).length) (fun i => (z i).count))
  have y : Fixed F (fun u : ((Frame F × Grid F) × ℕ) × ℕ =>
    choose u.1.1.1 u.1.1.2 u.1.2 u.2) := by circuit
  exact (x.fst.fst.fst.pair (x.fst.snd.fst.pair (k.pair v))).seq
    (paid_rows y _ b (fun i => (z i).high.room (z i).rank (z i).cols))

end NR15.Root.Slice
