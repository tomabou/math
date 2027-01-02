import NR15.Tier.QbWeave
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open NR53 NR15 NR15.Ruler Finset Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {solver : Sparse.Input F → Sparse.Stage F}
set_option maxHeartbeats 800000
open Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Postorder Postorder.Split Contacts.Remap Observed
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {u : Cursor F} {fees : Data F → ℕ → ℝ}
  {domain : Data F → Prop}

open NR53.Repair.Actual.Middle.Transit
variable {X : Type} {a : ι → X} {v : ι → Cursor F}
  {w : ι → Moves F} {g : ι → NR15.Log.Pair F}

variable {A : Type} (iss : Issuer F) (h : HotSolves solver)
  (nn : ∀ D j, 0 ≤ fees D j) (s : ComponentPaced solver domain fees)
include iss h nn s


theorem paced_woven {a : A → Data F} {src : A → Moves F}
    (o : ∀ i, domain (a i)) (e : ∀ i, Ready (a i)) (d : ∀ i, (src i).1.1 = (a i).width) :
    Paced F (fun i => (a i,src i)) (fun i => woven (src i) solver (a i))
      (fun i => (a i).tariff (fees (a i))) (fun i => (a i).depth) := by
  let T := fun i => (a i).tariff (fees (a i))
  let Q := fun i => (a i).depth
  let l := fun i => (a i).size
  let U := fun i => (a i).installment (fees (a i))
  have b : Budget T := fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (Data.fee_room (nn (a i)))
  let g := fun i => (a i,src i)
  let f := fun i => weaveTo (src i) solver (a i)
  have p := Paced.input (F:=F) (a:=g) (T:=T) (Q:=Q)
  have k : Fixed F (fun _ : Data F × Moves F => NR15.Log.blank F) := by wireStep
  refine Paced.amortized (s:=f) (U:=U) (n:=l)
    b (fun i j _ => Cursor.charged nn (a i,j)) 1
    (fun i => by simpa [U,T,l] using Data.amortized (e i) (fees (a i)))
    p.fst.fst.fst.snd.fst.fst ((k.paid g b).paced Q) ?_
  have z := Paced.input (F:=F) (a:=fun j : Tick l => ((g j.1,j.2.val),f j.1 j.2.val))
    (T:=fun j => U j.1 j.2.val) (Q:=fun j => Q j.1)
  have y := ((z.fst.fst.fst.pair z.fst.snd).pair z.fst.fst.snd).pair z.snd
  exact y.seq (paced_weave (v₀:=fun j : Tick l => (a j.1,j.2.val))
    (w₀:=fun j => src j.1) (g₀:=fun j => f j.1 j.2.val)
    iss h nn s (fun j => o j.1) (fun j => e j.1) (fun j => j.2.isLt) (fun j => d j.1))

theorem ComponentPaced.woven {a : ι → Data F} {src : ι → Moves F}
    (o : ∀ i, domain (a i)) (e : ∀ i, Ready (a i)) (d : ∀ i, (src i).1.1 = (a i).width) :
    Paced F (fun i => (a i,src i)) (fun i => Review.woven (src i) solver (a i))
      (fun i => (a i).tariff (fees (a i))) (fun i => (a i).depth) := by
  let X := {x : Data F × Moves F // domain x.1 ∧ Ready x.1 ∧ x.2.1.1 = x.1.width}
  exact (paced_woven (a:=fun i : X => i.val.1) (src:=fun i => i.val.2)
    iss h nn s (fun i => i.property.1) (fun i => i.property.2.1) (fun i => i.property.2.2)).pull
      (fun i => ⟨(a i,src i),o i,e i,d i⟩)

end NR53.Repair.Actual.Forest.Review
