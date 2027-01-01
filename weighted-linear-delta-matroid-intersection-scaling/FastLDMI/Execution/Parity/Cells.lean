import FastLDMI.Execution.Parity.Driver
import FastLDMI.Execution.Parity.Scalar
import FastLDMI.Execution.Expression.Correct
import FastLDMI.Numeric.Entry.Code.Sign

/-! # The two halving sites in the signed entry and the decoder -/

namespace FastLDMI.ParityAudit
open Numeric.Entry.Code Steps

variable {K X : Type} [Field K] {i : ℕ}

/-- The two halves are exact as equalities in ℤ. Their charged decoder
returns the incoming prefix, even for a negative fee. -/
structure Slot (l u b : ℤ) : Prop where
  marked : u = 4*(b-l)
  first : u = u/2 + u/2
  second : u/2 = u/2/2 + u/2/2
  quarter : u/2/2 = b-l
  readback : (Global.decodeEntry l u).val = b
  time : (Global.decodeEntry l u).time = 11

theorem Fees.slots {a : Scaling.Arg X i} (h : Fees a) :
    ∃ b : Fin i → ℤ, ∀ j, Slot a.2.1 (a.2.2 j) (b j) := by
  obtain ⟨b,e⟩ := h
  refine ⟨b,fun j => ?_⟩
  rw [e]
  change Slot _ (4*(b j-a.2.1)) _
  exact ⟨rfl,by omega,by omega,by omega,Global.decodeEntry_ok _ _,rfl⟩

/-- The events leading to the fetch of the fee. Both copies have the
same route through two sum tags and the stored argument pair. -/
def fetched (u : ℤ) : Evaluation ℤ :=
  ⟨u,[.load,.jump,.load,.tag,.branch,.load,.jump,
      .load,.jump,.load,.tag,.branch,.load,.jump,
      .load,.jump,.load,.jump,.load,.jump,.load,.jump,.load,.jump,.load,
      .load,.jump,.load,.store,.store,.jump,.fetch]⟩

def charge (K : Type) [Field K] (u : ℤ) :=
  (fetched u).compose (entryOp (Op.halve (K:=K)))

theorem price_paths (m : ℕ) (a : First.Input i K) (j : Fin i) :
    runEntry (First.prices m i) (a,.inr (.inl j)) = charge K (a.2.2 j) ∧
    runEntry (First.prices m i) (a,.inr (.inr j)) = charge K (a.2.2 j) := ⟨rfl,rfl⟩

def Initial (a : First.Input i K) : Prop :=
  ∃ b : Fin i → ℤ, ∀ j, Slot a.2.1 (a.2.2 j) (b j) ∧
    ∀ m : ℕ, (runEntry (First.prices m i) (a,.inr (.inl j))).Emits (2*(b j-a.2.1)) 34 ∧
      (runEntry (First.prices m i) (a,.inr (.inr j))).Emits (2*(b j-a.2.1)) 34

theorem Fees.initial {a : First.Input i K} (h : Fees a) : Initial a := by
  obtain ⟨b,v⟩ := h.slots
  refine ⟨b,fun j => ⟨v j,fun m => ?_⟩⟩
  rw [(price_paths m a j).1,(price_paths m a j).2]
  have w : (charge K (a.2.2 j)).Emits (2*(b j-a.2.1)) 34 := by
    refine ⟨?_,rfl⟩
    change a.2.2 j / 2 = _
    rw [(v j).marked]
    omega
  exact ⟨w,w⟩

end FastLDMI.ParityAudit
