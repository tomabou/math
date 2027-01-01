import FastLDMI.Audit.Harvest.Branch
import FastLDMI.Pulse.Scalar
import FastLDMI.Execution.Steps.Walk

namespace FastLDMI.Audit.HarvestTrace
open LDMI Steps
noncomputable section

def plus (a b : ℕ) : Replay (Pulse.plus a b) :=
  ⟨⟨a+b,[.load,.load,.index]⟩,rfl,rfl⟩

def le (a b : ℕ) : Replay (Pulse.le a b) :=
  ⟨⟨decide (a ≤ b),[.load,.load,.compare]⟩,rfl,rfl⟩

def lt (a b : ℕ) : Replay (Pulse.lt a b) :=
  ⟨⟨decide (a < b),[.load,.load,.compare]⟩,rfl,rfl⟩

def low (a b : ℕ) : Replay (Pulse.low a b) :=
  ⟨⟨if a ≤ b then a else b,[.load,.load,.compare,.branch,.load]⟩,
   by exact (min_def a b).symm,rfl⟩

def minus (a b : ℕ) : Replay (Pulse.minus a b) :=
  ⟨⟨if b ≤ a then a-b else 0,[.load,.load,.compare,.branch] ++
      (if b ≤ a then [.index] else [.literal])⟩,by
    change (if b ≤ a then a-b else 0) = a-b
    split <;> omega,by by_cases h : b ≤ a <;> simp [h,Pulse.minus]⟩

def eqIndex {A : Type} [e : DecidableEq A] (d : Axis A) (a b : A) :
    Replay (Pulse.equal d a b) :=
  ⟨⟨@decide (a=b) (Evaluation.addressEq d a b),[.load,.load,.compare]⟩,
   by rw [Subsingleton.elim (Evaluation.addressEq d) e]; rfl,rfl⟩

def add (a b : ℤ) : Replay (Pulse.intAdd a b) :=
  ⟨⟨a+b,[.load,.load,.arithmetic]⟩,rfl,rfl⟩

def sub (a b : ℤ) : Replay (Pulse.intSub a b) :=
  ⟨⟨a-b,[.load,.load,.arithmetic]⟩,rfl,rfl⟩

def eqInt (a b : ℤ) : Replay (Pulse.intEq a b) :=
  ⟨⟨decide (a = b),[.load,.load,.compare]⟩,rfl,rfl⟩

def ltInt (a b : ℤ) : Replay (Pulse.intLT a b) :=
  ⟨⟨decide (a < b),[.load,.load,.compare]⟩,rfl,rfl⟩

def half (a : ℤ) : Replay (Pulse.scalar .halve a) :=
  ⟨⟨a/2,[.load,.divide,.store]⟩,rfl,rfl⟩

def natural (a : ℕ) : Replay (Pulse.scalar .ofNat a) :=
  ⟨⟨(a : ℤ),[.load,.tag,.store]⟩,rfl,rfl⟩

def magnitude (a : ℤ) : Replay (Pulse.scalar .absolute a) :=
  ⟨⟨a.natAbs,[.load,.arithmetic,.store]⟩,rfl,rfl⟩

def toNat (a : ℤ) : Replay (Pulse.toNat a) :=
  link (ltInt a 0) fun b => test b (fun _ => literal 0) (fun _ => magnitude a)

def parity (a : ℤ) : Replay (Pulse.parity a) :=
  link (half a) fun x =>
  link (add x x) fun y =>
  link (sub a y) fun z =>
  eqInt z 1

def odd (a : ℕ) : Replay (Pulse.odd a) :=
  link (natural a) parity

def either (x y : Bool) : Replay (Pulse.either x y) :=
  test x (fun _ => literal true) (fun _ => reference y)

def both (x y : Bool) : Replay (Pulse.both x y) :=
  test x (fun _ => reference y) (fun _ => literal false)

def neg (x : Bool) : Replay (Pulse.neg x) :=
  test x (fun _ => literal false) (fun _ => literal true)

def restrict (m i : ℕ) : Replay (Pulse.restrict m i) := by
  unfold Pulse.restrict
  exact branch (lt i m) (fun h => retag (some (⟨i,h⟩ : Fin m))) (fun _ => literal none)

end
end FastLDMI.Audit.HarvestTrace
