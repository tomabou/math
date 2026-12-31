import NR53.WideLabPackHigh

/-! Both sets of row boundaries and both lists of monitored addresses come from the recorded input arrays. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Pack
open Finset Matrix Skew Front Nested Postorder.Split Postorder.Split.Pages
open Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {i j k l n m o t r b a q : ℕ} {ι : Type*} {T : ι → ℝ}
  {p : Mem ℕ} {d : Table} {f f₀ f₁ : Mem Bool} {w : Ids}

open Branched.Reduce
variable {x : Strip}

local notation "pt" => Postorder.Split.cut

open NR53.Branched NR53.Branched.Refill
variable {y : Refill.File F} {v : Fast.Ranges}

open Phys.Bands
variable {z : Postorder.Job F} {u : Ids}

theorem paid_upper (a : ι → Refill.File F × Fast.Ranges × Ids)
    (h : Budget T) (l : ∀ i, ((a i).2.1.1.1:ℝ) ≤ T i) :
    Paid F a (fun i => upper (a i).1 (a i).2.1 (a i).2.2) T := by
  let p := Paid.input (F:=F) (a:=a) (T:=T)
  let r := p.fst.fst.fst.snd.snd
  exact (r.fst.pair r.snd.fst.snd).pair ((p.snd.fst.fst.seq ((paid_tips _ h l).seq
    (paid_pinSet _ h l))).pair p.snd.snd)

theorem paid_fences (a : ι → ℕ × Mem Bool × Ids)
    (h : Budget T) (l : ∀ i, ((a i).2.2.1:ℝ) ≤ T i)
    (g : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => fences (a i).1 (a i).2.1 (a i).2.2) T := by
  let p := Paid.input (F:=F) (a:=a) (T:=T)
  let q := Fixed.var (F:=F) (X:=(ℕ × Mem Bool × Mem Bool) × ℕ)
  let y := q.fst.snd.snd
  exact (p.fst.pair (p.snd.fst.pair (p.snd.snd.seq (paid_pinSet _ h l)))).seq
    (Fixed.left.payTab (.bit false) (((q.fst.snd.fst.get q.snd).either (y.get q.snd)).either
      (y.get (q.snd.inc (.num 1)))) _ h g)

open Postorder.Split.Pages.Compressed

theorem paid_lower (a : ι → Postorder.Job F × ℕ × Ids × Ids)
    (h : Budget T) (l : ∀ i, ((a i).2.2.1.1:ℝ) ≤ T i)
    (g : ∀ i, indexFee (lights (a i).1.width (a i).2.1,(a i).1) ≤ T i) :
    Paid F a (fun i => lower (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2) T := by
  let p := Paid.input (F:=F) (a:=a) (T:=T)
  let q := Fixed.var (F:=F) (X:=(Postorder.Job F × ℕ × Ids × Ids) × ℕ)
  have h₀ (i) : ((a i).1.width:ℝ) ≤ T i :=
    ((line_size _).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (line_pos _))))).trans (g i)
  have t : Paid F a (fun i => lights (a i).1.width (a i).2.1) T :=
    Fixed.left.fst.snd.fst.fst.payTab (.bit false) (q.snd.lt q.fst.snd.fst) _ h h₀
  have e := (t.pair p.fst).seq ((Compressed.paid_bits _).mono g)
  have z := p.fst.fst.fst
  exact (z.pair p.fst.fst.snd.fst.snd).pair (((z.pair (e.pair p.snd.snd.fst)).seq
    (paid_fences _ h l (fun i => (row_count_le ..).trans (g i)))).pair p.snd.snd.snd)

end NR53.Wedge.Spin.Deferred.Ledger.Pack
