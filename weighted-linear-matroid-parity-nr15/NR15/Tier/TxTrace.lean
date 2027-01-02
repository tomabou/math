import NR15.Tier.TwBill
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius.March
open NR53 Finset Front Classical NR15.Chamber
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ}
set_option maxHeartbeats 700000

variable {m : ℕ}
def fee (x : Seat F) := Desk.charge x.1
theorem fee_pos (x : Seat F) : 1 ≤ fee x := Desk.charge_pos _
def rounds (x : Seat F) := Vault.rounds x.1.1.2
structure Admissible (x : Seat F) : Prop where
  less : rem (transit x) < rem x
  start : Desk.Sound x.1
  stage : Desk.Sound (pre x)
  le : Desk.charge (pre x) ≤ fee x
  keep : fee (transit x) = fee x
  store : rounds (transit x) ≤ rounds x + 2

inductive Trace : Seat F → Seat F → ℕ → Prop
  | stop (u : Seat F) (e : rem u = 0) : Trace u u 0
  | go (u v : Seat F) (m : ℕ) (d : Admissible u)
      (h : Trace (transit u) v m) : Trace u v (m+1)

variable {s t : Seat F}

theorem Trace.le (x : Trace s t m) : m ≤ rem s := by
  induction x with
  | stop => exact Nat.zero_le _
  | go _ _ _ d _ ih => exact Nat.succ_le_of_lt (ih.trans_lt d.less)

theorem Trace.done (x : Trace s t m) (e : rem s = 0) : t = s := by
  cases x with
  | stop => rfl
  | go _ _ _ d => exact False.elim (Nat.not_lt_zero _ (d.less.trans_eq e))

theorem Trace.tail (x : Trace s t m) (e : 0 < rem s) :
    ∃ l, m = l+1 ∧ Trace (transit s) t l ∧ Admissible s := by
  cases x with
  | stop _ d => exact False.elim (Nat.ne_of_gt e d)
  | go _ _ _ d h => exact ⟨_,rfl,h,d⟩

abbrev Job (F : Type) [Field F] [DecidableEq F] :=
  {u : Seat F × Seat F × ℕ // Trace u.1 u.2.1 u.2.2}

def expense (s : Seat F) (m : ℕ) := ((m:ℝ)+1)*fee s

theorem enough (s : Seat F) (m : ℕ) : fee s ≤ expense s m :=
  le_mul_of_one_le_left (zero_le_one.trans (fee_pos _)) (by simp)



theorem add_one (s : Seat F) (m : ℕ) (d : Admissible s) :
    fee s + expense (transit s) m = expense s (m+1) := by
  rw [expense,d.keep,expense,Nat.cast_add_one]
  ring

theorem paid_jobs :
    Paid F (fun j : Job F => j.val.1) (fun j => j.val.2.1)
      (fun j => expense j.val.1 j.val.2.2) := by
  let a := fun j : Job F => j.val.1
  let m := fun j : Job F => j.val.2.2
  let t := fun j : Job F => decide (0 < rem (a j))
  have b (j : Job F) := fee_pos (a j)
  have r : Fixed F (fun s : Seat F => rem s) := by circuit
  have p := ((Fixed.num 0).lt r).paid a b
  refine Paid.runWhile (a:=a) (n:=fun j => rem (a j)) (g:=t)
    m (fun j => j.property.le) b (fun _ => enough ..) ?_
    (r.paid a (fun j => (b j).trans (enough ..))) p
    (fun j => transit (a j.val)) ?_ ?_
  · intro j h
    exact j.property.done (Nat.eq_zero_of_not_pos (of_decide_eq_false h))
  · intro j
    obtain ⟨l,h,g,d⟩ := j.val.property.tail (of_decide_eq_true j.property)
    refine ⟨⟨(transit (a j.val),j.val.val.2.1,l),g⟩,?_,rfl,rfl,?_⟩
    · exact Nat.lt_of_succ_le h.ge
    change fee (a j.val) + expense (transit (a j.val)) l ≤ expense (a j.val) j.val.val.2.2
    rw [h,add_one _ _ d]
  apply pay_transit _ (fun _ => fee_pos _)
  · intro j
    obtain ⟨_,_,_,d⟩ := j.val.property.tail (of_decide_eq_true j.property)
    exact d.start
  · intro j;exact le_rfl
  · intro j
    obtain ⟨_,_,_,d⟩ := j.val.property.tail (of_decide_eq_true j.property)
    exact d.stage
  intro j
  obtain ⟨_,_,_,d⟩ := j.val.property.tail (of_decide_eq_true j.property)
  exact d.le

theorem paid_trace (a b : ι → Seat F) (m : ι → ℕ) (t : ∀ i, Trace (a i) (b i) (m i)) :
    Paid F a b (fun i => expense (a i) (m i)) :=
  paid_jobs.pull (fun i => ⟨(a i,b i,m i),t i⟩)


theorem Trace.rounds_le (x : Trace s t m) : rounds t ≤ rounds s + 2*m := by
  induction x with
  | stop => simp
  | go _ _ _ d _ ih => have := d.store;omega

end NR15.Radius.March
