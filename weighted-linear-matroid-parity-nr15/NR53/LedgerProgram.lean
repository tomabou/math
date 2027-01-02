import NR53.LedgerAt
import NR53.RegistryInput

/-! Building the terminal instance takes one rectangular scan of the current state. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Branched
section
open Packing Front Ordinary Recovery.Extract
open Recovery (Region)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
namespace Reading

def time (x : Reading F) := aspect x.cabinet.1.1.1.1

omit [DecidableEq F] in
theorem budget (x : Reading F) : 1 ≤ x.time := aspect_bound _

theorem pay_plan (v : I → Reading F) :
    Paid F v (fun i => (v i).plan) (fun i => (v i).time) := by
  have a := Paid.input (F:=F) (a:=v) (T:=fun i => (v i).time)
  have b : Budget (fun i => (v i).time) := fun _ => budget _
  have l (i) : ((v i).size:ℝ) ≤ (v i).time := (aspect_box _).2.1
  have y := (a.fst.fst.pair ((Fixed.num 0).paid v b)).thenFixed fixed_start b
  have d := y.fst.fst
  have lit := d.seq (lit_cost _)
  have s := (y.pair a.fst.snd).seq (IndexStack.paid_active _ b l)
  have n := a.fst.fst.fst.fst.fst.fst.fst
  have u := (n.pair s).seq (linksAt_cost _ b l)
  have x := Fixed.var (F:=F) (X:=Drive F)
  have t := d.thenFixed (((Fixed.num 2).times x.fst.fst.fst.snd).inc (.num 1)) b
  exact lit.pair (((t.pair a.snd.fst.snd).pair
    (d.fst.snd.pair (u.pair s.snd.snd))).pair
    ((a.snd.fst.fst.pair (a.snd.snd.fst.pair a.fst.fst.fst.snd)).pair a.snd.snd.snd))

end Reading
end

/-! A uniform interpreter for the full and truncated ordinary requests including all original labels. -/
section
open Packing Recovery.Extract
open Recovery (Region)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
namespace Reading
variable {x : Reading F}
variable {k : ℕ} {δ : ℝ}

omit [Field F] [DecidableEq F] in
theorem target_bound {z : Region} (m : z.m = 2*x.height+1) (n : z.N ≤ 12*(x.size+1)) :
    Recovery.target δ z.m z.N ≤ Recovery.target δ (2*x.height+1) (12*(x.size+1)) := by
  rw [m]
  exact Recovery.target_width δ _ n

def expense (k : ℕ) (δ : ℝ) (C J K L M : ℕ) (x : Reading F) : ℝ :=
  C*x.time + (J*startTime x.plan + (K*charge k δ (dispatch x.plan) (13*x.size) +
    L*Recovery.target δ (2*x.height+1) (12*(x.size+1)) + M*((x.rows:ℝ)+x.pairs+1)))

def bill (k : ℕ) (δ : ℝ) (x : Reading F) :=
  x.time + (startTime x.plan + (charge k δ (dispatch x.plan) (13*x.size) +
    Recovery.target δ (2*x.height+1) (12*(x.size+1)) + ((x.rows:ℝ)+x.pairs+1)))

theorem bill_ge : x.time ≤ bill k δ x := by
  apply le_add_of_nonneg_right
  unfold startTime charge NR53.Interval.rate Ordinary.Route.multiplier Recovery.target WideChoice.tariff WideChoice.price wideTime
  positivity

theorem bill_one : 1 ≤ bill k δ x := x.budget.trans bill_ge

theorem price (C J K L M : ℕ) :
    expense k δ C J K L M x ≤ ((C+J+K+L+M:ℕ):ℝ) * bill k δ x := by
  unfold expense bill
  rw [mul_add _ x.time,mul_add _ (startTime x.plan),mul_add _ (_ + Recovery.target _ _ _),
    mul_add _ (charge _ _ _ _)]
  have a : 0 ≤ x.time := zero_le_one.trans x.budget
  have b : 0 ≤ startTime x.plan := by unfold startTime; positivity
  have c : 0 ≤ charge k δ (dispatch x.plan) (13*x.size) := by
    unfold charge NR53.Interval.rate Ordinary.Route.multiplier; positivity
  have d : 0 ≤ Recovery.target δ (2*x.height+1) (12*(x.size+1)) := by
    exact Recovery.target_nn ..
  gcongr <;> omega

end Reading
end

end NR53.Branched
