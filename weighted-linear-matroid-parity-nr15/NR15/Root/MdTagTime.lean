import NR15.Root.MdTagged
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

open NR53.Wedge.Spin.Deferred.Nested.Cut

theorem paid_find (a : ι → Scale F × ℕ) (N : ι → ℕ)
    (w : ∀ i, (a i).1.1.1.width ≤ N i)
    (g : ∀ i, cut (a i).1.2 ((a i).2+1) ≤ N i) :
    Paid F a (fun i => find (a i).1 (a i).2) (fun i => rate (N i)) := by
  let X := Scale F × ℕ
  let l (x : X) := cut x.1.2 (x.2+1)
  let T := fun i => base (N i)
  have v : Budget T := fun _ => one_base _
  have b := v.pull (fun i : ι × ℕ => i.1)
  have u : Fixed F l := by unfold l; circuit
  let z := fun i : ι × ℕ => (a i.1,i.2)
  have y := Paid.input (F:=F) (a:=z) (T:=fun i => T i.1)
  have q := (y.fst.fst.fst.pair y.snd).seq (Lens.paid_judge _ b (fun i => base_nat (w i.1)))
  have f : Fixed F (fun x : (X × ℕ) × Bool => decide (l x.1.1 ≤ x.1.2) ||
    decide (cut x.1.1.1.2 x.1.1.2 ≤ x.1.2) && x.2) := by unfold l; circuit
  let p := fun i => Front.Archive.stopAt (l (a i)) (probe (a i).1 (a i).2)
  refine (Bisect.paid (a:=a) (f:=p) v u ((y.pair q).thenFixed f b)).mono ?_
  intro i
  change _ ≤ rate (N i)
  rw [rate,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (logFactor_mono (g i)))
    (zero_le_one.trans (one_base _))

theorem paid_any (a : ι → (Postorder.Split.Table × Mem ℕ) × ℕ) (b : Budget S)
    (v : ∀ i, ((a i).1.1.1:ℝ) ≤ S i) :
    Paid F a (fun i => any (a i).1.1 (a i).1.2 (a i).2) S := by
  let X := (Postorder.Split.Table × Mem ℕ) × ℕ
  have f : Fixed F (fun x : (X × ℕ) × Bool =>
    x.2 || member x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2) := by circuit
  exact Fixed.left.fst.fst.payScan (.bit false) f a b v

theorem paid_tags (a : ι → Scale F) (N : ι → ℕ)
    (w : ∀ i, (a i).1.1.width ≤ N i) (t : ∀ i, (a i).1.1.depth ≤ N i)
    (g : ∀ i, ∀ k < (a i).2.1, cut (a i).2 (k+1) ≤ N i)
    (u : ∀ i, base (N i) ≤ S i) (c : ∀ i, ((a i).2.1:ℝ)*rate (N i) ≤ S i) :
    Paid F a (fun i => tags (a i)) S := by
  have b : Budget S := fun i => (one_base _).trans (u i)
  let l := fun i => (a i).2.1
  let d := fun i => (a i).1.1.depth
  let T := fun i => rate (N i)
  let U := fun i => (l i:ℝ)+1
  have v : Budget T := fun i => line_one _
  have p : Budget U := fun i => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h : Fixed F (fun _ : Scale F => (0:ℕ)) := by circuit
  have q := Paid.tabulate (f:=fun i => find (a i)) (a:=a) (n:=l) b v 1
    (by simpa [T,l] using c) Paid.input.snd.fst (h.paid a b)
    (paid_find (fun i : Tick l => (a i.1,i.2.val)) (fun i => N i.1)
      (fun i => w i.1) (fun i => g i.1 i.2.val i.2.isLt))
  have x := Paid.input (F:=F) (T:=S) (a:=a)
  let r := fun i => (a i,tab 0 (l i) (find (a i)))
  have z := Paid.input (F:=F) (a:=r) (T:=S)
  have f : Fixed F (fun _ : Scale F × Mem ℕ => false) := by circuit
  let m := fun i : Tick d => (r i.1,i.2.val)
  have y := Paid.input (F:=F) (T:=fun i => U i.1) (a:=m)
  have e := ((y.fst.fst.snd.pair y.fst.snd).pair y.snd).seq (paid_any _
    (p.pull (fun i : Tick d => i.1)) (fun _ => le_add_of_nonneg_right zero_le_one))
  refine (x.pair q).seq (Paid.tabulate (f:=fun i => any (a i).2 (r i).2) (a:=r) (n:=d)
    b p 2 ?_ z.fst.fst.fst.snd.fst.fst (f.paid r b) e)
  intro i
  have j : (d i:ℝ) ≤ base (N i) := base_nat (t i)
  have j' : (d i:ℝ) ≤ rate (N i) := j.trans (le_mul_of_one_le_right
    (zero_le_one.trans (one_base _)) (Nat.one_le_cast.mpr (logFactor_pos _)))
  unfold U
  rw [mul_add,mul_one,mul_comm (d i:ℝ) (l i:ℝ),Nat.cast_ofNat,two_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left j' (Nat.cast_nonneg _)).trans (c i))
    (j.trans (u i))

end NR15.Root.Slice
