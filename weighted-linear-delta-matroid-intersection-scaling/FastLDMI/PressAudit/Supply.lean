import FastLDMI.PressAudit.Plan
import FastLDMI.Dale.Main

/-! The actual recursive builder returns only programs with the indicated source layouts. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Arms Global.Finder Crag
variable [Field K] [DecidableEq H]

theorem joined (d : Axis H) (b : Bool) (B : Matrix H H K) (A : Site H K)
    {T W : Folio V H K} (x : Available T) (y : Available W) :
    Available (Weir.join d b B A T W).val := by
  obtain ⟨p,h⟩ := x
  obtain ⟨q,k⟩ := y
  exact ⟨.join b p q,join_run h k b⟩

theorem compiled (d : Axis H) (B : Matrix H H K)
    (f : Weir.Flag H K) (g : Weir.Method V H K)
    (h : ∀ A b, Available (g A b).val) (l : List (Site H K)) :
    Available (Weir.compile d B f g l).val := by
  induction l with
  | nil =>
    rw [Weir.compile]
    exact ⟨.nil,nil_represents⟩
  | cons A l ih =>
    rw [Weir.compile]
    simp only [Pulse.bind_val,Pulse.ref_val]
    exact joined d (f A).val B A (h A (f A).val) ih

variable [Fintype H] [DecidableEq K]

theorem short (d : Axis H) (δ : Finset H) (m : H → H) (A : Site H K)
    (o : TJ.Extended.Reply H K) (n : ℕ) :
    Available (Brook.install V d δ m A o n).val :=
  ⟨.short o (Brook.choose d δ m A o n).val,short_run o (Brook.choose d δ m A o n).val⟩

variable [DecidableEq V]

theorem long (w : Axis V) (d : Axis H) (π : H → V) (k t : V) (p : H)
    (X : Quay.Atlas H K) :
    Available (Lagoon.install w d π k t p X).val := by
  let s := (Cay.Code.badge w π k t X.Z.1.1).val
  let r := (Cay.Code.prune π s X.Z.2.2).val
  exact ⟨.long p X.U X.o r,long_run p X.U X.o r⟩

theorem method (w : Axis V) (d : Axis H) (C : Context V H K) (q : H → H) (p : H)
    (r : List H) (k : ℕ) (A : Site H K) (b : Bool) :
    Available (Dale.method w d C q p r k A b).val := by
  rw [Dale.method,Pulse.test_val]
  split
  · simp only [Lagoon.compute,Pulse.bind_val]
    apply long
  · simp only [Brook.compute,Pulse.bind_val]
    apply short

theorem supplied [Fintype V] (w : Axis V) (d : Axis H) (C : Context V H K)
    (f : H → K) (q : H → H) (p : H) (r : List H) (k : ℕ) :
    Available (Dale.compute w d C f q p r k).val :=
  compiled d C.form (Dale.flag C.star p) (Dale.method w d C q p r k)
    (method w d C q p r k) (Dale.prepare d C p r f).val

end
end FastLDMI.PressAudit
