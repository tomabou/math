import NR15.Root.MdUndo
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
set_option maxHeartbeats 1600000 in
theorem paid_retreat (a : ι → Update F) (v : Budget S)
    (r : ∀ i, ((a i).1.1.width:ℝ) ≤ S i)
    (b : ∀ i, ((a i).1.1.tape.1:ℝ) ≤ S i)
    (e : ∀ i, ((((a i).1.1.spanAt (a i).1.2).1.1 *
      ((a i).1.1.spanAt (a i).1.2).2.1:ℕ):ℝ) ≤ S i) :
    Paid F a (fun i => (a i).1.1.reverse (a i).1.2 (a i).2) S := by
  let B := (Frame F × Piecewise F) × ℕ
  let f := fun (x : B) => unwrite x.1.1 x.1.2 x.2
  have u := Paid.input (F:=F) (a:=a) (T:=S)
  have p : Fixed F (fun x : Update F => ((x.2,x.1.1.input x.1.2),x.1.1.width)) := by circuit
  have w : Fixed F (fun x : (B × ℕ) × ℕ => f x.1.1 x.1.2 x.2) := by
    unfold f
    circuit
  have y := u.fst.seq (paid_field _ v r b)
  exact ((p.paid _ v).pair (u.snd.pair y)).seq (paid_patch (next:=f) _ v w e)

theorem paid_unwind (a : ι → Glare F × Frame F) (N : ι → ℕ)
    (v : Budget S) (b : ∀ i, ((a i).1.strips.1:ℝ) * ((N i+1:ℕ):ℝ) ≤ S i)
    (x : ∀ i, Within (a i).1 (N i)) :
    Paid F a (fun i => scan (a i).2 (a i).1.back (a i).1.strips.1) S := by
  let B := fun i => (a i).1.strips.1
  let U := fun i => ((N i+1:ℕ):ℝ)
  let f := fun i => scan (a i).2 (a i).1.back
  have u : Budget U := Budget.of_nat fun _ => Nat.succ_pos _
  refine Paid.loop (a:=a) (n:=B) (s:=f) v u 1 (by simpa [B,U] using b)
    Paid.input.fst.fst.snd.snd.fst Paid.input.snd ?_
  let Y := fun t : Tick B => ((a t.1,t.2.val),f t.1 t.2.val)
  have e := u.pull (fun t : Tick B => t.1)
  have r := Paid.input (F:=F) (a:=Y) (T:=fun t => U t.1)

  have w : Fixed F (fun x : ((Glare F × Frame F) × ℕ) × Frame F =>
      ((x.1.1.1,x.1.1.1.strips.1-(x.1.2+1)),x.2)) := by circuit
  refine (w.paid Y e).seq (paid_retreat _ e
    (fun t => Nat.cast_le.mpr (Nat.le_succ_of_le (x t.1).width))
    (fun t => Nat.cast_le.mpr (Nat.le_succ_of_le (x t.1).count)) ?_)
  intro t
  have h : t.2.val < (a t.1).1.strips.1 := t.2.isLt
  exact Nat.cast_le.mpr (Nat.le_succ_of_le ((x t.1).span
    ((a t.1).1.strips.1-(t.2.val+1)) (by omega)))

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}

theorem paid_recover (z : ∀ i, Safe (n₀ i) (N₀ i) (a₀ i) (f i) (p i) (l₀ i) (m₀ i))
    (V : ι → Grid F) (b : Budget S)
    (r : ∀ i, ((f i).1:ℝ) * ((N₀ i+1:ℕ):ℝ) ≤ S i) :
    Paid F (fun i => surveyCode (n₀ i) (a₀ i) (f i) (p i) (l₀ i) (m₀ i) (V i))
      (fun i => recover (n₀ i) (a₀ i) (f i) (p i) (l₀ i) (m₀ i) (V i)) S := by
  let A := fun i => surveyCode (n₀ i) (a₀ i) (f i) (p i) (l₀ i) (m₀ i) (V i)
  have x := Paid.input (F:=F) (a:=A) (T:=S)
  have g := x.fst.snd.fst
  have k := x.fst.snd.snd
  have v := (g.fst.fst.pair (g.snd.fst.pair k)).seq (paid_intervals _ b
    (fun i => (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.add_le_add_right (z i).within.count 1)) (Nat.cast_nonneg _)).trans (r i)))
  have h := ((x.fst.fst.pair g.fst).pair (g.snd.snd.pair v)).pair (x.snd.fst.pair k)
  have y : Fixed F (fun x : Grid F => blank x) := by circuit
  exact ((h.pair (x.snd.snd.thenFixed y b)).seq (paid_unwind _ N₀ b
    (fun i => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (z i).le)
      (Nat.cast_nonneg _)).trans (r i)) (fun i => (z i).within))).fst


end NR15.Root.Slice
