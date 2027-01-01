import FastLDMI.Audit.CellOrigin.Descendant
import FastLDMI.Audit.CellOrigin.Copies

/-!
# No delayed field expression in a saved record

There is a single fixed table X in the context. The data varying from
fork to fork have no field-valued component or field-operation slot.
A terminal read is always the same finite instruction, even for a node
nested many levels below the most recent root.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

/-- Per-fork data. The shared table handle is fixed throughout this arena. -/
structure Ticket (V : Type) where
  labels : V → V
  prices : V → ℤ

namespace Ticket

def capture (y : Stripe V K) : Steps.Evaluation (Ticket V) :=
  ⟨⟨y.m,y.q⟩,[.load,.load,.load,.allocate,.store,.store,.store]⟩

def read (X : Matrix V V K) (t : Ticket V) (i j : V) : Steps.Evaluation K :=
  let e := entry X t.labels i j
  ⟨e.value,.load :: e.events⟩

def decode (X : Matrix V V K) (t : Ticket V) : Bed V K :=
  ⟨t.labels,t.prices,Matrix.of fun i j => (read X t i j).value⟩

theorem capture_val (X : Matrix V V K) (y : Stripe V K) :
    decode X (capture y).value = held X y := by
  rw [held_eq]
  have e : Matrix.of (fun i j => (read X (capture y).value i j).value) =
      Replay.marked y.m X := by
    ext i j
    exact (entry_exact X y.m i j).1
  rw [decode,e];rfl

theorem capture_price (X : Matrix V V K) (y : Stripe V K) :
    (capture y).events.length ≤ (Replay.Code.save y X).time ∧
    (capture y).events.length ≤ (View.attach y.m X).time :=
  ⟨show 7 ≤ 16 by decide,le_rfl⟩

theorem read_price (X : Matrix V V K) (t : Ticket V) (i j : V) :
    (read X t i j).value = (Pulse.cell (decode X t).B i j).val ∧
    (read X t i j).events.length ≤ (Pulse.cell (decode X t).B i j).time :=
  ⟨rfl,Nat.succ_le_succ (entry_exact X t.labels i j).2⟩

/-- The handles are either the input's or the results of earlier paid
tabulations. Each resulting entry was written to its own slot. -/
def Issued (d : Axis V) (x : Stripe V K) (s : ℕ) (t : Ticket V) : Prop :=
  (t.labels = x.m ∧ t.prices = x.q) ∨
  ∃ a b, Written d a ∧ Written d b ∧ t.labels = a.val ∧ t.prices = b.val ∧
    a.time + b.time ≤ s

theorem issued {d : Axis V} {X : Matrix V V K} {x y : Stripe V K}
    {n s : ℕ} (h : History d X x n y s) :
    Issued d x s (capture y).value := by
  cases h with
  | seed => exact .inl ⟨rfl,rfl⟩
  | @append n z t h p =>
    obtain ⟨a,b,_⟩ := p.written d X z
    exact .inr ⟨_,_,a,b,rfl,rfl,by unfold Instruction.ticks;omega⟩

/-- The witness for a nested record also accounts for the *next*
instruction which allocated the handle. The initial nodes are untouched
by this statement. -/
theorem locate {d : Axis V} {X : Matrix V V K} {x y : Stripe V K}
    {n s : ℕ} {b : Bed V K} (h : History d X x n y s) (u : Stored b y) :
    Stored b x ∨
    ∃ j r z, j < n ∧ History d X x j z r ∧ Issued d x r (capture z).value ∧
      r + (capture z).events.length ≤ s ∧ decode X (capture z).value = b := by
  rcases h.locate u with old | ⟨j,r,z,l,a,g,e⟩
  · exact .inl old
  exact .inr ⟨j,r,z,l,g,issued g,a,(capture_val X z).trans e.symm⟩

end Ticket

end
end FastLDMI.Audit.CellOrigin
