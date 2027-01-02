import NR15.Tier.QaPricing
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


theorem paid_weave (iss : Issuer F) (h : HotSolves solver)
    (t : Budget T) (p : Paid F a v T) (r : Paid F a w T) (b : Paid F a g T)
    (f : Paid F a (fun i => (v i).patchAt solver) T)
    (e : ∀ i, Ready (v i).1) (l : ∀ i, (v i).2 < (v i).1.size)
    (q : ∀ i, (v i).base ≤ T i) (d : ∀ i, (w i).1.1 = (v i).width) :
    Paid F a (fun i => weave (w i) solver (v i).1 (v i).2 (g i)) T := by
  have u := p.thenFixed fixed_accept t
  let z := fun i => shoot (w i) solver (v i).1 (v i).2 (g i)
  have c := p.seq ((Cursor.paid_cool v).mono q)
  refine Paid.choose (b:=fun i => if (v i).cold then g i else z i) (d:=g)
    t u ?_ (b.pull Subtype.val)
  let I := {i // (v i).accepted = true}
  let m := fun i : I => i.val
  have s : ∀ i : I, (v (m i)).Active := fun i =>
    ⟨e _,Data.live.mpr ⟨l _,i.property⟩⟩
  have y := paid_shoot iss h (fun i : I => t i.val) (p.pull m) (r.pull m) (b.pull m)
    (f.pull m) s (fun i => q i.val) (fun i => d i.val)
  exact Paid.choose (b:=fun i : I => g i.val) (d:=fun i => z i.val) (fun i : I => t i.val)
    (c.pull m) ((b.pull m).pull Subtype.val) (y.pull Subtype.val)

variable {A : Type} {v₀ : A → Cursor F} {w₀ : A → Moves F} {g₀ : A → NR15.Log.Pair F}
  (iss : Issuer F) (h : HotSolves solver) (nn : ∀ D j, 0 ≤ fees D j)
  (s : ComponentPaced solver domain fees)
include iss h nn s

theorem paced_weave (o : ∀ i, domain (v₀ i).1) (e : ∀ i, Ready (v₀ i).1)
    (l : ∀ i, (v₀ i).2 < (v₀ i).1.size) (d : ∀ i, (w₀ i).1.1 = (v₀ i).width) :
    Paced F (fun i => ((v₀ i,w₀ i),g₀ i))
      (fun i => weave (w₀ i) solver (v₀ i).1 (v₀ i).2 (g₀ i))
      (fun i => Cursor.charge fees (v₀ i)) (fun i => (v₀ i).depth) := by
  let a := fun i => ((v₀ i,w₀ i),g₀ i)
  let b := fun i => (a i,(v₀ i).patchAt solver)
  let t := fun i => Cursor.charge fees (v₀ i)
  have x := Paced.input (F:=F) (a:=a) (T:=t) (Q:=fun i => (v₀ i).depth)
  have y := Paid.input (F:=F) (a:=b) (T:=t)
  exact (x.pair (x.fst.fst.seq (hot_paced_item iss h nn s o e l).fst)).thenPaid
    (paid_weave iss h (fun i => Cursor.charged nn (v₀ i)) y.fst.fst.fst y.fst.fst.snd
      y.fst.snd y.snd e l (fun i => Cursor.base_le nn _) d)

end NR53.Repair.Actual.Forest.Review
