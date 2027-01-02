import NR15.Tier.SrRows
import NR53.PaidWhile

/-! The chronological direct solver stops on the cabinet's own
remaining-time field. The fee is proportional to the number of
executed scans even for a large integer upper bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}

def left (s : Bundle F) := leftTime s.1.1

inductive Trace : Bundle F → Bundle F → ℕ → Prop
  | stop (u : Bundle F) (e : left u = 0) : Trace u u 0
  | go (u v : Bundle F) (m : ℕ) (d : left (update u) < left u)
      (h : Trace (update u) v m) : Trace u v (m+1)

variable {s t : Bundle F}

theorem Trace.le (x : Trace s t m) : m ≤ left s := by
  induction x with
  | stop => exact Nat.zero_le _
  | go _ _ _ d _ ih => exact Nat.succ_le_of_lt (ih.trans_lt d)

theorem Trace.done (x : Trace s t m) (e : left s = 0) : t = s := by
  cases x with
  | stop => rfl
  | go _ _ _ d => exact False.elim (Nat.not_lt_zero _ (d.trans_eq e))

theorem Trace.tail (x : Trace s t m) (e : 0 < left s) :
    ∃ l, m = l+1 ∧ Trace (update s) t l := by
  cases x with
  | stop _ d => exact False.elim (Nat.ne_of_gt e d)
  | go _ _ _ _ h => exact ⟨_,rfl,h⟩

abbrev Job (F : Type) [Field F] [DecidableEq F] :=
  {u : Bundle F × Bundle F × ℕ // Trace u.1 u.2.1 u.2.2}

def expense (s : Bundle F) (m : ℕ) := ((m:ℝ)+1)*fee s

theorem enough (s : Bundle F) (m : ℕ) : fee s ≤ expense s m :=
  le_mul_of_one_le_left (zero_le_one.trans (fee_pos _)) (by simp)

theorem next_fee (s : Bundle F) : fee (update s) = fee s := rfl

theorem add_one (s : Bundle F) (m : ℕ) :
    fee s + expense (update s) m = expense s (m+1) := by
  rw [expense,next_fee,expense,Nat.cast_add_one]
  ring

theorem paid_jobs :
    Paid F (fun j : Job F => j.val.1) (fun j => j.val.2.1)
      (fun j => expense j.val.1 j.val.2.2) := by
  let a := fun j : Job F => j.val.1
  let m := fun j : Job F => j.val.2.2
  let t := fun j : Job F => decide (0 < left (a j))
  have b (j : Job F) := fee_pos (a j)
  have r : Fixed F (fun s : Bundle F => left s) := by circuit
  have p := ((Fixed.num 0).lt r).paid a b
  refine Paid.runWhile (a:=a) (n:=fun j => left (a j)) (g:=t)
    m (fun j => j.property.le) b (fun _ => enough ..) ?_
    (r.paid a (fun j => (b j).trans (enough ..))) p
    (fun j => update (a j.val)) ?_ (paid_update _)
  · intro j h
    exact j.property.done (Nat.eq_zero_of_not_pos (of_decide_eq_false h))
  intro j
  obtain ⟨l,h,g⟩ := j.val.property.tail (of_decide_eq_true j.property)
  refine ⟨⟨(update (a j.val),j.val.val.2.1,l),g⟩,?_,rfl,rfl,?_⟩
  · exact Nat.lt_of_succ_le h.ge
  change fee (a j.val) + expense (update (a j.val)) l ≤ expense (a j.val) j.val.val.2.2
  rw [h,add_one]

theorem paid_trace (a b : I → Bundle F) (m : I → ℕ) (t : ∀ i, Trace (a i) (b i) (m i)) :
    Paid F a b (fun i => expense (a i) (m i)) :=
  paid_jobs.pull (fun i => ⟨(a i,b i,m i),t i⟩)

end NR15.Small.Screen
