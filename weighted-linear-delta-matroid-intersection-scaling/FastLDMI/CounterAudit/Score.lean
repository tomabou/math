import FastLDMI.CounterAudit.Slots
import FastLDMI.TS2.Current.Limit

/-! Fold the adjacent absolute and signed views into one sign test and conditional subtraction. -/

namespace FastLDMI.CounterAudit
open LDMI Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U W R T I K A B : Type}

private def signed (q : V → ℤ) (i : V) := do
  let x ← Pulse.read q i
  let z ← Pulse.scalar .absolute x
  Pulse.scalar .ofNat z

def price (q : V → ℤ) (i : V) : Evaluation ℤ :=
  let x := magnitude (q i)
  ⟨(x.value : ℤ),[.load,.load,.fetch,.jump] ++ x.events ++ [.index]⟩

theorem price_ok (q : V → ℤ) (i : V) :
    (price q i).Emits |q i| 11 := by
  refine ⟨?_,rfl⟩
  simp only [price,(magnitude_ok _).1,Int.natCast_natAbs]

private theorem signed_ok (q : V → ℤ) (i : V) :
    (price q i).Emits (signed q i).val (signed q i).time := by
  refine ⟨?_,rfl⟩
  simp only [price,(magnitude_ok _).1]
  rfl

def prices (q : V → ℤ) : List V → Evaluation ℤ
  | [] => ⟨0,[.tag,.branch,.literal]⟩
  | i::l =>
    let x := price q i
    let y := prices q l
    ⟨x.value+y.value,[.tag,.branch,.load,.load] ++ x.events ++ [.jump] ++ y.events ++
      [.jump,.load,.load,.arithmetic]⟩

private theorem prices_ok (q : V → ℤ) (l : List V) :
    let r := Pulse.roll l (signed q) 0 Pulse.intAdd
    (prices q l).Emits r.val r.time := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    dsimp only
    rw [prices,Pulse.roll]
    constructor
    · dsimp only [Pulse.intAdd]
      rw [(signed_ok q i).1,ih.1]
    simp only [Pulse.intAdd,List.length_append,List.length_cons,List.length_nil,
      (signed_ok q i).2,ih.2]

theorem score_ok (v : Axis V) (q : V → ℤ) :
    let r := TS2.Current.score v q
    (prices q v.indices).Emits r.val r.time := prices_ok q _

end
end FastLDMI.CounterAudit
