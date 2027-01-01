import FastLDMI.ReductionAudit.Connect

/-! # Syntactic certificate for subprograms that do no weight arithmetic -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}

def quiet : Control → Bool
  | .wzero | .plus | .minus | .half | .le => false
  | .seq a b | .pair a b | .scan _ _ a b => quiet a && quiet b
  | .cond d a b | .casesOpt d a b | .casesSum d a b => quiet d && quiet a && quiet b
  | .tab _ _ a => quiet a
  | _ => true

theorem silent {f : A → B} {p : Code o f} {x : A} (h : quiet p.control = true) :
    Safe L p x := by
  induction p with
  | atom a => apply primitive; cases a <;> first | exact True.intro | contradiction
  | reciprocal => intro r e; exact e
  | pair a b ia ib | seq a b ia ib =>
    rw [Code.control,quiet,Bool.and_eq_true] at h
    first | exact Safe.pair (ia h.1) (ib h.2) | exact Safe.seq (ia h.1) (ib h.2)
  | cond t a b it ia ib =>
    simp only [Code.control,quiet,Bool.and_eq_true] at h
    exact Safe.cond (it h.1.1) (ia h.1.2) (ib h.2)
  | casesOpt t a b it ia ib =>
    simp only [Code.control,quiet,Bool.and_eq_true] at h
    exact Safe.casesOpt (it h.1.1) (ia h.1.2) (fun _ => ib h.2)
  | casesSum t a b it ia ib =>
    simp only [Code.control,quiet,Bool.and_eq_true] at h
    exact Safe.casesSum (it h.1.1) (fun _ => ia h.1.2) (fun _ => ib h.2)
  | tab d k a ia =>
    rw [Code.control,quiet] at h
    exact Safe.tab (fun _ => ia h)
  | scan d k s a b ia ib =>
    rw [Code.control,quiet,Bool.and_eq_true] at h
    exact Safe.scan (ia h.1) (fun _ _ => ib h.2)

end FastLDMI.ReductionAudit
