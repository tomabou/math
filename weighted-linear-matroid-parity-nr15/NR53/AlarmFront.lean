import NR53.AlarmDelay
import NR53.Travel

/-! For the concrete numerical move, append one active source row for the single base direction. The remaining independent deadlines are precisely the end of the move and the branch disappearances. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
open NR53.Front
variable {a : Drive F}

def frontPrice (a : Drive F) : Axis :=
  fun b j => if b = true ∧ j = a.1.1.1.2 then a.2.1 else a.1.2 j
def frontSpeed (a : Drive F) : Axis :=
  fun b j => if b = true ∧ j = a.1.1.1.2 then -1 else rateAt (rootMap a) j
def frontTable (a : Drive F) : Grid F :=
  fun j i => if j = a.1.1.1.2 then raySource a.1.1 (rootMap a) i else
    if markAt (rootMap a) i = markAt (rootMap a) j then 0 else bend a.1.1 (rootMap a) i j

def shape (u : Plan) (a : Drive F) :=
  rows u = a.1.1.1.2 + 1 ∧ cols u = a.1.1.1.1

def deadline (a : Drive F) :=
  leastTime a.2.2.1 a.1.1.1.1 (Front.due a (rootMap a))

theorem deadline_le (a : Drive F) : deadline a ≤ a.2.2.1 :=
  ((least_iff _ _ _ _).mp (le_refl (deadline a))).1

theorem entry_delay (l : j < a.1.1.1.2) (i : ℕ) :
    delayAt a.2.2.1 (frontPrice a) (frontSpeed a) (frontTable a) j i =
      edgeLimit a (rootMap a) i j := by
  simp only [delayAt,frontPrice,frontSpeed,frontTable,edgeLimit,l.ne, and_false,
    Bool.false_eq_true,false_and,↓reduceIte]
  split <;> simp [*]

theorem extra_delay (a : Drive F) (i : ℕ) :
    delayAt a.2.2.1 (frontPrice a) (frontSpeed a) (frontTable a) a.1.1.1.2 i =
      baseLimit a (rootMap a) i := by
  simp [delayAt,frontPrice,frontSpeed,frontTable,baseLimit,add_comm]

theorem ticks_rectangle (e : shape u a) :
    d ≤ ticks a (rootMap a) ↔ d ≤ deadline a ∧
      Each u a.2.2.1 (frontPrice a) (frontSpeed a) (frontTable a) d := by
  rw [ticks_iff,deadline,least_iff,Each,e.1,e.2]
  constructor
  · rintro ⟨v,r⟩
    refine ⟨⟨v,fun i z => (r i z).1⟩,fun j g i b => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ g) with t|t
    · rw [entry_delay t];exact (r i b).2.2 j t
    · rw [t,extra_delay];exact (r i b).2.1
  · rintro ⟨⟨v,r⟩,q⟩
    refine ⟨v,fun i t => ⟨r _ t,?_,fun j h => ?_⟩⟩
    · rw [← extra_delay];exact q _ (Nat.lt_succ_self _) i t
    · rw [← entry_delay h];exact q _ (Nat.lt_succ_of_lt h) i t

end NR53.Alarm
