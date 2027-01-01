import FastLDMI.Audit.Price.Stage

/-! # Trial bounds on the exact deterministic journal -/

namespace FastLDMI.Audit.Price
open Numeric Numeric.Dispatch CallTree
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 3300

variable {I K X : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock} {l : Dual.Limits}
  {i j : Log E} {z : Zone} {P : Mask m} {r : Route m}
  {k : Choice} {w : Window} {d : Fin m → ℕ} {ind : Bool} {c : Option ℕ}

theorem introduction (p : Opening E x y i) : Listed l i := by
  cases p with
  | plain _ a => exact cat (empty (cmd_operations ..)) (listed a trivial)
  | marked _ a b =>
    exact cat (cat (empty (cmd_operations ..)) (listed a trivial)) (listed b trivial)

theorem exit (p : Dual.FinishRun l E r x y a) :
    ∃ i, Finish E r x y i ∧ Listed l i := by
  cases p with
  | cut u _ =>
    exact ⟨_,.cut u,cat (listed u trivial) (empty (cmd_instructions ..))⟩
  | special u _ go =>
    obtain ⟨_,v,h⟩ := individual go
    exact ⟨_,.special u v,cat (cat (listed u trivial) (empty (cmd_instructions ..))) h⟩

theorem epoch (p : Dual.EpochRun l E x y a) (ht : t ≤ E.n) :
    ∃ i, Epoch E x y i ∧ Listed l i := by
  cases p with
  | @go x _ _ _ _ _ _ _ _ o _ s f =>
    have cap := budget ht x
    rw [←enter_out] at s cap
    obtain ⟨_,u,_⟩ := Opening.exists o.run
    obtain ⟨_,v,g⟩ := interval s cap
    obtain ⟨_,w,h⟩ := exit f
    exact ⟨_,.go u v w,cat (cat (introduction u) g) h⟩

theorem steps (p : Dual.RoundsRun l E x y a) (ht : t ≤ E.n) :
    ∃ i, Rounds E x y i ∧ Listed l i := by
  induction p with
  | done x e _ =>
    rw [←count_out] at e
    refine ⟨_,.done x e,empty ?_⟩
    simp only [checks,cmd_append,cmd_instructions,cmd_operations,List.nil_append]
  | more live p _ ih =>
    rw [←count_out] at live
    obtain ⟨_,u,g⟩ := epoch p ht
    obtain ⟨_,v,h⟩ := ih
    refine ⟨_,.more live u v,cat (cat (empty ?_) g) h⟩
    simp only [checks,cmd_append,cmd_instructions,cmd_operations,List.nil_append]

theorem recorded (p : Dual.DigitRun l E x y a) (q : Digit E x y i)
    (d : Numeric.Deterministic E.op) (ht : t ≤ E.n) : Listed l i := by
  cases p with
  | go _ align _ r =>
    obtain ⟨_,u,_⟩ := Align.exists align
    obtain ⟨_,v,h⟩ := steps r ht
    have e := q.unique d (.go u v)
    rw [e.2]
    exact cat (alignment u) h

variable [Field K] [DecidableEq K] {u : ℕ}
    {p : Global.Bank m u K} {v : Global.Vouchers} {k : Global.Prices}

theorem page (w : Global.Covered p v k) (j : History.Page p) :
    Listed j.limits j.log := recorded j.proof j.path w.det w.terminal

end FastLDMI.Audit.Price
