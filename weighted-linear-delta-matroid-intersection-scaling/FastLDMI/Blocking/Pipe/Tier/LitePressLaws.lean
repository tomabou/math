import FastLDMI.Blocking.Pipe.Tier.LitePress

/-! A physical event consumes the old credit and transfers any unused credit to its unique successor. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
open Flow
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {X T U Z : Type} {C E C₁ E₁ : Finset I}
    {code : Flow.Controller L₀ W₀ p} {mat : I → I → K} {area : Domain I}
    {inbox : Station.Inbox I K}

variable {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {hw : Realizes area mat code dev} {label : Receipt I K D β.Wire}
    {x y z : dev.State} {as' bs' : List α.Wire} {cs' : List β.Wire}
    {f₀ : Pulse I β.Wire}

variable {script : Flow.Script I K D L₀ W τ} {rig : Rig I K D α}
    {line : WiringPlan area mat L₀ W script rig}
    {child : Flow.Script I K D L₀ W v} {under : Rig I K D β}
    {evidence : WiringPlan area mat L₀ W child under}


variable {port : Port I K D} {T₀ : port.Table} {X₀ : rig.State} {Y₀ : under.State}

variable {evs : List (StageEvent I P Q R)} {last : Option R}
   {z₀ : α.Wire} {sheet : Sheet τ}

theorem installed_columns (h : bill.columns ⊆ C) : bill.stock C = C :=
  union_eq_left.mpr h

theorem bill_parts {v : Spool.Bill I} (h : (bill.join v).columns ⊆ C) :
    bill.columns ⊆ C ∧ v.columns ⊆ C :=
  union_subset_iff.mp h

theorem use_input (hw : Realizes area mat code dev) (l : Loaded area mat inbox C)
    (a : hw.valid C C s x) (t : p s = .need g) (o : α.rel C d₀ z₀) :
    ∃ f, dev.driver inbox x = .need f ∧ hw.valid C C (g d₀) (f z₀) ∧
      dev.note inbox (.receive x z₀) = hw.mark (.receive s d₀) ∧
      dev.eventFee inbox (.receive x z₀) + dev.bank (f z₀) ≤
        128*Flow.eventPrice code (.receive s d₀) + dev.bank x := by
  have y := hw.wait Subset.rfl l a t
  obtain ⟨j,b,k,e⟩ := hw.need Subset.rfl l a t o
  refine ⟨fun z => (dev.take inbox x z).value.1,?_,j,b,?_⟩
  · simp only [Chip.driver,materialize,y]
  have v := Credit.settles e
  have w : dispatchTime + dispatchTime ≤ 127*inputThen := by decide
  have eq : dev.pollFee inbox x = (code.look s).cost+dispatchTime := by
    unfold Chip.pollFee;rw [y]
  simp only [Chip.eventFee,eq,Flow.eventPrice]
  omega


theorem use_output (hw : Realizes area mat code dev) (l : Loaded area mat inbox C)
    (a : hw.valid C C s x) (t : p s = .give e₀ r) (q : e₀.bill.columns ⊆ C) :
    ∃ f z, dev.driver inbox x = .give f z ∧ hw.valid C C r z ∧
      β.aligned C e₀ f ∧ dev.note inbox (.send x f) = hw.mark (.send s e₀) ∧
      dev.eventFee inbox (.send x f) + dev.bank z ≤
        128*Flow.eventPrice code (.send s e₀) + dev.bank x := by
  obtain ⟨f,z,k,h,b,e⟩ := hw.give Subset.rfl l a t
  rw [installed_columns q] at b h
  refine ⟨f,z,?_,b,h,?_,?_⟩
  · simp only [Chip.driver,materialize,k]
  · simp only [Chip.note,k]
  have v := Credit.settles e
  have w : dispatchTime ≤ 127*outputThen := by decide
  have eq : dev.pollFee inbox x = Credit.settled (dev.bank x) (dev.bank z) (code.look s).cost+dispatchTime := by
    unfold Chip.pollFee;rw [k]
  simp only [Chip.eventFee,eq,Flow.eventPrice,Cable.bit h]
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

