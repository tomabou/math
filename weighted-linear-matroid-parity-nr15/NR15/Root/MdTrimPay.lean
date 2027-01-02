import NR15.Root.MdClipped
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tidy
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
variable {X : Type} {L : ι → ℝ}

theorem pay_clip (a : ι → (ℕ × Replace.Packet F) × Mem Bool) (h : Budget L)
    (u : ∀ i, ((a i).1.2.1:ℝ) ≤ L i) :
    Paid F a (fun i => clip (a i).1.1 (a i).1.2 (a i).2) L := by
  let Y := ((ℕ × Replace.Packet F) × Mem Bool) × Ids
  let r := fun i => enumerate (a i).2 (a i).1.2.1
  let w := fun i => (a i,r i)
  have y : Paid F a r L :=
    Fixed.enumerate (n:=fun x : (ℕ × Replace.Packet F) × Mem Bool => x.1.2.1)
      (ok:=fun x => x.1.2 x.2) (by circuit) (by circuit) a h u
  apply (Paid.input.pair y).seq
  have e (i) : ((r i).1:ℝ) ≤ L i := le_trans (Nat.cast_le.mpr (rank_le _ _)) (u i)
  have v : Fixed F (fun x : Y => x.2.1) := by circuit
  have p : Fixed F (fun _ : Y => ((0,(fun _ => 0),0,0,fun _ => false) : Replace.Directive)) :=
    by circuit
  have b : Fixed F (fun x : Y × ℕ => x.1.1.1.2.2.1.2 (x.1.2.2 x.2)) := by circuit
  have t : Fixed F (fun _ : Y => (fun _ => 0 : Mem F)) := by circuit
  have q : Fixed F (fun x : Y × ℕ => x.1.1.1.2.2.2 (x.1.2.2 x.2)) := by circuit
  have j : Paid F w w L := Paid.input
  exact j.snd.fst.pair ((j.fst.fst.fst.pair (v.payTab p b w h e)).pair (v.payTab t q w h e))

theorem pay_walk (a : ι → Data) (h : Budget L) (l : ∀ i, ((a i).count : ℝ) ≤ L i) :
    Paid F a (fun i => (a i).indexed) L := by
  have d : Fixed F (fun x : Data => x.count) := by circuit
  have b : Fixed F (fun _ : Data => fun _ : ℕ => (0:ℕ)) := by circuit
  have t : Fixed F (fun x : (Data × ℕ) × Mem ℕ =>
      store x.2 (x.1.2+1) (x.2 x.1.2 + if x.1.1.keep x.1.2 then 1 else 0)) := by circuit
  exact d.payScan b t a h l

theorem pay_names (a : ι → Data) (h : Budget L)
    (l : ∀ i, ((a i).count : ℝ) ≤ L i) (u : ∀ i, ((a i).cuts.1:ℝ) ≤ L i) :
    Paid F a (fun i => (a i).names) L := by
  let P := Data × Mem ℕ
  have d : Fixed F (fun x : P => x.1.cuts.1) := by circuit
  have b : Fixed F (fun _ : P => false) := by circuit
  have t : Fixed F (fun x : P × ℕ =>
      decide (x.1.2 (pt x.1.1.cuts x.2) < x.1.2 (pt x.1.1.cuts (x.2+1)))) := by circuit
  have r := (Paid.input.pair (pay_walk (F:=F) a h l)).seq (d.payTab b t _ h u)
  exact (Paid.input.pair r).seq (Fixed.enumerate (n:=fun x : Data × Mem Bool => x.1.cuts.1)
    (ok:=fun x => x.1.2 x.2) (by circuit) (by circuit) _ h u)

theorem pay_out (a : ι → Data) (h : Budget L)
    (l : ∀ i, ((a i).count : ℝ) ≤ L i)
    (u : ∀ i, ((a i).cuts.1:ℝ)+1 ≤ L i)
    (r : ∀ i, ((a i).cuts.1:ℝ)*((a i).width+1:ℝ) ≤ L i) :
    Paid F a (fun i => (a i).out) L := by
  have c (i) : ((a i).names.1:ℝ) ≤ (a i).cuts.1 := Nat.cast_le.mpr (rank_le _ _)
  let P := Data × Mem ℕ × Ids
  have p := pay_names (F:=F) a h l (fun i => by linarith [u i])
  let w := fun i => (a i,(a i).indexed,(a i).names)
  apply (Paid.input.pair ((pay_walk a h l).pair p)).seq
  have y : Paid F w w L := Paid.input
  have b : Fixed F (fun x : P => x.2.2.1+1) := by circuit
  have d : Fixed F (fun _ : P => ((0,0) : ℕ × ℕ)) := by circuit
  have t : Fixed F (fun x : P × ℕ =>
      ((0:ℕ), if x.2 = 0 then 0 else x.1.2.1 (pt x.1.1.cuts (x.1.2.2.2 (x.2-1)+1)))) := by
    circuit
  refine (y.snd.snd.fst.pair (b.payTab d t _ h ?_)).pair ?_
  · intro i
    change (((a i).names.1+1:ℕ):ℝ) ≤ _
    push_cast
    linarith [u i,c i]
  have f := Fixed.var (F:=F) (X:=P)
  have g : Fixed F (fun x : P × ℕ × ℕ =>
    x.1.2.1 (x.1.1.pos (x.1.2.2.2 x.2.1 * x.1.1.width + x.2.2))) := by circuit
  exact NR53.Flat.copy (f:=fun x k i => x.2.1 (x.1.pos (x.2.2.2 k*x.1.width+i)))
    w (.num 0) f.snd.snd.fst f.fst.fst.fst.fst g h (fun i => le_trans
      (mul_le_mul_of_nonneg_right (c i) (by positivity)) (r i))

end NR15.Root.Tidy
