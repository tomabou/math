import NR15.Root.MdEnvelope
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


/-- Each update only touches the maximal selected component. -/
abbrev Glare (F : Type) :=
  ((ℕ × Replace.Packet F) × (Mem ℕ × Layers)) × Mem Bool × Mem Bool

def levelData (n : ℕ) (κ : Replace.Packet F) (p₀ : Mem ℕ) (L : Layers) (b m : Mem Bool) :
    Glare F := (((n,κ),p₀,L),b,m)

namespace Glare
variable (x : Glare F)
abbrev width := x.1.1.1
abbrev tape := x.1.1.2
abbrev address := x.1.2.1
abbrev strips := x.1.2.2
abbrev dark := x.2.1
abbrev low := x.2.2
abbrev headAt (k) := crown x.tape x.low x.strips k
abbrev spanAt (k) := field x.width x.tape x.dark x.low x.strips k
abbrev input (k) := window x.tape x.address x.strips k
abbrev next (k) := proceed x.width x.tape x.address x.strips x.dark x.low k

end Glare

theorem paid_field (a : ι → Glare F × ℕ) (v : Budget S)
    (r : ∀ i, ((a i).1.width:ℝ) ≤ S i)
    (b : ∀ i, ((a i).1.tape.1:ℝ) ≤ S i) :
    Paid F a (fun i => (a i).1.spanAt (a i).2) S := by
  let A := Glare F × ℕ
  have u : Fixed F (fun x : A => x.1.tape.1) := by circuit
  have w : Fixed F (fun x : (A × ℕ) × ℕ =>
      if x.1.1.1.low x.1.2 && places x.1.1.1.tape x.1.2
        (Spur.point x.1.1.1.tape (Hull.stop x.1.1.1.strips x.1.1.2))
      then x.1.2 else x.2) := by circuit
  have e : Paid F a (fun i => (a i).1.headAt (a i).2) S := u.payScan (.num 0) w a v b
  let B := Glare F × ℕ
  have y : Fixed F (fun x : B => x.1.width) := by circuit
  have c : Fixed F (fun x : B × ℕ => red x.1.1.tape x.1.1.dark x.1.2 x.2) := by circuit
  have d : Fixed F (fun x : B × ℕ => places x.1.1.tape x.1.2 x.2) := by circuit
  let g := fun i => ((a i).1,(a i).1.headAt (a i).2)
  exact (Paid.input.fst.pair e).seq ((y.enumerate c g v r).pair (y.enumerate d g v r))

abbrev Update (F : Type) := (Glare F × ℕ) × Frame F

set_option maxHeartbeats 1600000 in
theorem paid_proceed (a : ι → Update F) (v : Budget S)
    (r : ∀ i, ((a i).1.1.width:ℝ) ≤ S i)
    (b : ∀ i, ((a i).1.1.tape.1:ℝ) ≤ S i)
    (e : ∀ i, ((((a i).1.1.spanAt (a i).1.2).1.1 *
      ((a i).1.1.spanAt (a i).1.2).2.1:ℕ):ℝ) ≤ S i) :
    Paid F a (fun i => (a i).1.1.next (a i).1.2 (a i).2) S := by
  let B := (Frame F × Piecewise F) × ℕ
  let f := fun (x : B) => writeCell x.1.1 x.1.2 x.2
  have u := Paid.input (F:=F) (a:=a) (T:=S)
  have p : Fixed F (fun x : Update F => ((x.2,x.1.1.input x.1.2),x.1.1.width)) := by circuit
  have w : Fixed F (fun x : (B × ℕ) × ℕ => f x.1.1 x.1.2 x.2) := by
    unfold f
    circuit
  have y := u.fst.seq (paid_field _ v r b)
  exact ((p.paid _ v).pair (u.snd.pair y)).seq (paid_patch (next:=f) _ v w e)

def scheduled (x : Glare F) (U : Frame F) := scan U x.next x.strips.1

structure Within (x : Glare F) (N : ℕ) : Prop where
  width : x.width ≤ N
  count : x.tape.1 ≤ N
  span : ∀ k < x.strips.1, (x.spanAt k).1.1 * (x.spanAt k).2.1 ≤ N

theorem paid_scheduled (a : ι → Glare F × Frame F) (N : ι → ℕ)
    (v : Budget S) (b : ∀ i, ((a i).1.strips.1:ℝ) * ((N i+1:ℕ):ℝ) ≤ S i)
    (x : ∀ i, Within (a i).1 (N i)) :
    Paid F a (fun i => scheduled (a i).1 (a i).2) S := by
  let B := fun i => (a i).1.strips.1
  let U := fun i => ((N i+1:ℕ):ℝ)
  let f := fun i => scan (a i).2 (a i).1.next
  have u : Budget U := Budget.of_nat fun _ => Nat.succ_pos _
  refine Paid.loop (a:=a) (n:=B) (s:=f) v u 1 (by simpa [B,U] using b)
    Paid.input.fst.fst.snd.snd.fst Paid.input.snd ?_
  let Y := fun t : Tick B => ((a t.1,t.2.val),f t.1 t.2.val)
  have e := u.pull (fun t : Tick B => t.1)
  have r := Paid.input (F:=F) (a:=Y) (T:=fun t => U t.1)
  exact ((r.fst.fst.fst.pair r.fst.snd).pair r.snd).seq (paid_proceed _ e
    (fun t => Nat.cast_le.mpr (Nat.le_succ_of_le (x t.1).width))
    (fun t => Nat.cast_le.mpr (Nat.le_succ_of_le (x t.1).count))
    (fun t => Nat.cast_le.mpr (Nat.le_succ_of_le ((x t.1).span _ t.2.isLt))))

variable {b₀ : Mem Bool}

def Small (n N : ℕ) (κ : Replace.Packet F) (b₀ : Mem Bool) (pick : ℕ → Prop) :=
  ∀ t < κ.1, pick t → (side n κ b₀ t).1.1 * (side n κ b₀ t).2.1 ≤ N

theorem Partition.within (z₀ : Partition D pick L) (h : Raw n χ κ D p₀)
    (u : ∀ k < κ.1, m k = true ↔ pick k) (a : n ≤ N) (b : κ.1 ≤ N)
    (x : Small n N κ b₀ pick) : Within (levelData n κ p₀ L b₀ m) N := by
  refine ⟨a,b,?_⟩
  intro k w
  have y := z₀.envelope h u w
  exact x _ y.bound y.chosen

end NR15.Root.Slice
