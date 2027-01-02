import NR53.StackRunQuery
import NR53.StackRunSamples
import NR53.StackRunSource
import NR53.StackRunFunding

/-! A uniform logarithmic bound for a frame lookup. The output is an individual typed frame, never a comparison of two arrays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}

abbrev Ask (F : Type) := (Cache F × ℕ) × ℕ

def price (q : Cache F) : ℝ := logFactor q.1.1.2.1.1

theorem price_pos (q : Cache F) : 1 ≤ price q := by
  unfold price;exact_mod_cast logFactor_pos _

/-! Construct the two interval directories and the boundary cache from the produced handover packet. -/
section
open Restart
open Contacts.Remap.Runs.Short (Issue gridTime stripeTime tapeTime tape_room stripe_pos grid_pos layerTime layer_pos)

theorem paid_targets (a : ι → Issue F) :
    Paid F a (fun j => targets (a j).1 (a j).2.1 (a j).2.2)
      (fun j => stripeTime (a j).1 (a j).2.1) := by
  let n := fun i => (a i).2.1.1
  let z := fun j : Tick n => (a j.1,j.2.val)
  have b : Budget (fun j => stripeTime (a j).1 (a j).2.1) := fun _ => stripe_pos _ _
  have h : Budget (fun i => layerTime (a i).1) := fun _ => layer_pos _
  have y := Fixed.var (F:=F) (X:=Issue F)
  have e := Fixed.var (F:=F) (X:=Issue F × ℕ)
  have t := Fixed.var (F:=F) (X:=(Issue F × ℕ) × ℕ)
  have q := Runs.Short.fix_position t.fst.fst.fst t.fst.fst.snd.snd t.fst.snd t.snd
  have g := e.fst.fst.fst.fst.fst.payTab (.num 0) q z
    (T:=fun j => layerTime (a j.1).1) (fun j => h j.1) (fun j =>
      (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))
  refine Paid.tabulate (n:=n) (base:=fun _ _ => 0)
    (f:=fun j k => tab 0 (a j).1.width (Runs.Short.position (a j).1 (a j).2.2 k))
    b h 1 ?_ (y.snd.fst.fst.paid a b) ((Fixed.num 0).empty.paid a b) g
  intro i
  rw [Nat.cast_one,one_mul,stripeTime]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (h.nonneg i)

theorem paid_spans (a : ι → Issue F) :
    Paid F a (fun j => spans (a j).1 (a j).2.1 (a j).2.2)
      (fun j => tapeTime (a j).1 (a j).2.1) := by
  have v := fun j => tape_room (a j).1 (a j).2.1
  have y := Paid.input (F:=F) (a:=a) (T:=fun j => tapeTime (a j).1 (a j).2.1)
  have r := (y.fst.pair y.snd.fst).seq ((Runs.Short.paid_grid _).mono (fun j => (v j).1))
  exact y.snd.fst.pair (r.pair ((paid_targets a).mono (fun j => (v j).2.1)))

def parts (y : Handover F) : Input F :=
  (y.2.1,spans y.1.1.1 y.1.2.1 y.1.2.2)

def ready (y : Handover F) := cache (parts y).1 (parts y).2

theorem time_le (y : Labeled F) :
    timing (parts (y,refolded y.1 y.2.1)) ≤ stripeTime y.1.1 y.2.1 := by
  change (y.1.1.count:ℝ)+((y.2.1.1:ℝ)+1)*((y.1.1.width:ℝ)+1) ≤
    ((y.2.1.1:ℝ)+1)*((y.1.1.width:ℝ)+y.1.1.count+1)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) y.2.1.1) (Nat.cast_nonneg (α:=ℝ) y.1.1.count)]

theorem paid_ready (a : ι → Labeled F) :
    Paid F (fun i => (a i,refolded (a i).1 (a i).2.1))
      (fun i => ready (a i,refolded (a i).1 (a i).2.1))
      (fun i => tapeTime (a i).1.1 (a i).2.1) := by
  let u := fun i => (a i,refolded (a i).1 (a i).2.1)
  have y := Paid.input (F:=F) (a:=u) (T:=fun i => tapeTime (a i).1.1 (a i).2.1)
  have z := (y.fst.fst.fst.pair y.fst.snd).seq (paid_spans _)
  exact (y.snd.fst.pair z).seq ((paid_cache _).mono (fun i =>
    (time_le (a i)).trans (tape_room _ _).2.1))

end

end NR53.Branched.Refill.Fast
