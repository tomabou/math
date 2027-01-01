import FastLDMI.Blocking.Pipe.Scalar.DescendA

/-! Closed realization of the whole speculative comparison transducer, including token dispatch and reception. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

structure Compiled (w : Zone I X K) (n : ℕ) (p : Driver I P Q R) where
  read : Program w n (accept p)
  look : Program w n (report p)

def readFront : Program w 130 (accept (front w)) := by
  let p := Program.arg w (Front I X K × Packet I X K)
  let v := (Program.expose (w:=w) (K:=K) .fore)
  let cu := (I → I) × (X → X)
  let z := Program.right w (Front I X K × Packet I X K) cu
  let t := (z.first.pair (z.last.pair (p.last.fst cu))).on .fore_notify
  refine (Program.cap (Program.cases (p.first.seq v) t (p.first.fst _))
    (by decide)).asFunction ?_
  rintro ⟨s,x⟩
  cases s with
  | idle => rfl
  | notify φ z j => by_cases h : z j.a = z j.b <;> simp only [accept,front,cart,inspect,h,
      if_true,if_false] <;> rfl
  | root φ z x y => cases h : probe w.plan.row w.plan.H x y <;>
      simp only [accept,front,cart,inspect,h] <;> rfl
  | look φ z sl v => cases h : probe w.plan.row w.plan.H sl.screen (w.diag sl.j) <;>
      simp only [accept,front,cart,inspect,h] <;> rfl
  | back φ z M v => cases v <;> rfl

def lookFront : Program w 12000 (report (front w)) := by
  let p := Program.no w ((I → I) × (X → X)) (Pulse I (Shipment I X K) × Front I X K)
  let q := p.switch ((announce w).switch ((inspectRoot w).switch
    ((inspectLane w).switch (unwindA w))))
  refine (Program.cap ((Program.expose (w:=w) .fore).seq q) (by decide)).asFunction ?_
  intro x;cases x <;> rfl

def requestCode : Compiled w 12000 (front w) :=
  ⟨(readFront w).cap (by decide),lookFront w⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
