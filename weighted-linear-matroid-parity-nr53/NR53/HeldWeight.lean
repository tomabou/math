import NR53.HeldAdaptive
import NR53.HeldIssueBase

/-! Every admissible prefix preserves the materialized matrix and delivers the same response. The online step thus invokes the same client code on the same state and never looks at later requests. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}
variable {δ : ℝ} {b o : Bool} {l : ℕ} {z : Frame F}
variable {S : Type}
variable {D : Client F S} {x : Session F S}

theorem LegalRun.ready_of (u : LegalRun D x c) (e : i ≤ x.1.2.2) (v : Stored (live D x i) w) :
    Ready x.1.1.1 x.1.1.2 x.1.2.1 (2*c) (live D x i).2.1 := by
  have t := v.good
  rw [live_dim] at t
  exact u.schedule.ready (live_traced.later e) t

theorem LegalRun.full (u : LegalRun D x c) (e : i ≤ x.1.2.2) (v : Stored (live D x i) w) :
    Ready (live D x i).1.1 (live D x i).1.2 x.1.2.1 (2*c) (live D x i).2.1 := by
  rw [live_dim]
  exact u.ready_of e v

theorem LegalRun.preserve (u : LegalRun D x c) (e : i ≤ x.1.2.2) :
    (∃ w, Stored (live D x i) w) ∧ Picture (live D x i) (whole D x i).2 := by
  induction i with
  | zero => exact ⟨⟨0,init_stored⟩,fun _ a _ b => init_view a b⟩
  | succ i ih =>
    obtain ⟨⟨w,v⟩,d⟩ := ih (Nat.le_of_succ_le e)
    have r := u.full (Nat.le_of_succ_le e) v
    have a := (u.admits (show i < _ from e)).refresh (s:=x.1.2.1) (k:=prior D x i)
    have t := Stored.refreshed (q:=request D x i) (k:=prior D x i) v r
    exact ⟨a.stored t,(d.refresh v r).update t a⟩

theorem LegalRun.ready (u : LegalRun D x c) (e : i ≤ x.1.2.2) :
    Ready x.1.1.1 x.1.1.2 x.1.2.1 (2*c) (live D x i).2.1 :=
  (u.preserve e).1.elim (fun _ v => u.ready_of e v)

theorem LegalRun.stored (u : LegalRun D x c) (e : i ≤ x.1.2.2) :
    Stored (live D x i) (2*c*x.1.2.1) := by
  obtain ⟨_,v⟩ := (u.preserve e).1
  exact ⟨v.good,(u.full e v).light,v.left,v.right⟩

theorem LegalRun.response_eq (u : LegalRun D x c) (e : i < x.1.2.2) :
    (issue (live D x i) x.1.2.1 (prior D x i) (request D x i)).1 =
      answerAt x.1.1.1 (whole D x i).2 (request D x i) := by
  have v := u.stored e.le
  have p := (u.preserve e.le).2.refresh (k:=prior D x i) (q:=request D x i) v (u.full e.le v)
  have t := p.respond (u.admits e).refresh
  change _ = answerAt (live D x i).1.1 _ _ at t
  rw [live_dim] at t
  exact t

/-! Only the number of outstanding outer products enters the materialization fee. It follows exactly the same recurrence as the projected schedule even when a pair transfer has changed the base. -/
theorem mass_issue {q : Command F} :
    mass (issue z s k q).2.2.1 =
      mass (before z.1.1 z.1.2 s k z.2.1 (marker q)) + unit (marker q) :=
  update_mass (z:=refresh z s k q) (q:=q)

def reference (D : Client F S) (x : Session F S) :=
  buffer x.1.1.1 x.1.1.2 x.1.2.1 (actions D x) x.2.2

theorem live_mass : mass (live D x i).2.1 = mass (reference D x i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change mass (issue (live D x i) x.1.2.1 (prior D x i) (request D x i)).2.2.1 =
      mass (process x.1.1.1 x.1.1.2 x.1.2.1 (prior D x i) (reference D x i) (actions D x i)).2
    rw [mass_issue,process,mass_step,live_dim]
    change _ = mass (before _ _ _ _ _ (marker (request D x i))) + unit (marker (request D x i))
    unfold before
    split
    · rw [ih]
    · simp [flush]

def pairsWork (D : Client F S) (x : Session F S) (i : ℕ) :=
  extra x.1.1.1 x.1.1.2 (request D x i)

def price (δ : ℝ) (D : Client F S) (x : Session F S) (c i : ℕ) :=
  ((call D x i).2:ℝ) + cost δ (live D x i) x.1.2.1 (2*c) (prior D x i) (request D x i)

theorem one_price : 1 ≤ price δ D x c i :=
  (one_cost ..).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem price_eq :
    price δ D x c i = ((call D x i).2:ℝ) +
      (billAt δ x.1.1.1 x.1.1.2 x.1.2.1 c (actions D x) x.2.2 i +
        (pairsWork D x i:ℝ)*localFee x.1.2.1 (2*c)) := by
  unfold price cost fee closing
  rw [live_dim,live_mass]
  rfl

/-! Total controller time and data-structure charges on the same execution, with separate counts of pair transfers scaled by their opposite dimensions. -/
def lineWork (D : Client F S) (x : Session F S) :=
  ∑ i ∈ range x.1.2.2, pairsWork D x i

def outside (D : Client F S) (x : Session F S) : ℝ :=
  ∑ i ∈ range x.1.2.2, ((call D x i).2:ℝ)

def plan (δ : ℝ) (D : Client F S) (x : Session F S) (c : ℕ) :=
  outside D x + total δ x.1.1.1 x.1.1.2 x.1.2.1 (2*c)
    (prior D x x.1.2.2) (x.1.2.2 + lineWork D x) (adds (actions D x) x.1.2.2)

def terminal (δ : ℝ) (D : Client F S) (x : Session F S) (c : ℕ) :=
  expense δ x.1.1.1 x.1.1.2 x.1.2.1 (2*c) (mass (live D x x.1.2.2).2.1)

theorem plan_eq :
    plan δ D x c = outside D x +
      (budgetAt δ x.1.1.1 x.1.1.2 x.1.2.1 c (actions D x) x.1.2.2 +
        (lineWork D x:ℝ)*localFee x.1.2.1 (2*c)) := by
  unfold plan prior budgetAt total
  push_cast;ring

theorem LegalRun.tally (h : LegalRun D x c) (δ : ℝ) :
    (∑ i ∈ range x.1.2.2, price δ D x c i) + terminal δ D x c ≤ plan δ D x c := by
  simp only [price_eq,sum_add_distrib,← sum_mul]
  rw [terminal,live_mass,plan_eq,lineWork,Nat.cast_sum]
  have v := h.schedule.amortized δ x.2.2
  unfold outside reference
  linarith only [v]

/-! Under the W.6 geometry the extra cost of pair transfers is absorbed in the scalar count. The controller's run time is kept separate. -/
def effort (D : Client F S) (x : Session F S) :=
  work x.1.1.1 x.1.1.2 (x.1.2.2 + lineWork D x) (adds (actions D x) x.1.2.2)

theorem lineWork_eq :
    lineWork D x =
      #((range x.1.2.2).filter (fun i => tag (request D x i) = 1 ∧ dir (request D x i) = true)) *
        x.1.1.2 +
      #((range x.1.2.2).filter (fun i => tag (request D x i) = 1 ∧ dir (request D x i) = false)) *
        x.1.1.1 := by
  rw [← smul_eq_mul,← sum_const,← smul_eq_mul,← sum_const,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases a : dir (request D x i) <;> by_cases b : tag (request D x i) = 1 <;>
    simp [pairsWork,extra,span,axis,a,b]

end NR53.Held.Online
