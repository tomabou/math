import FastLDMI.Wave.Act

/-! # Retaining the emitted script and the handoff result

Two continuations out of Wave.enter now appear explicitly under thenRun.
No charge is computed from a second invocation. -/

open LDMI Matrix Finset
namespace FastLDMI.Audit.Reuse
open Arms Arms.Dag Arms.TJ Arms.TJ.Cull Wave
noncomputable section
variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {o : Order I} {A : Finset I} {p k : I} {s z : Wave.State I}
    {r : Wave.Note I K} {d : Wave.Input I K} {n : ℕ}

def thenRun {X Y : Type} (u : Measured X) (f : X → Measured Y) : Measured Y :=
  let v := f u.result
  ⟨v.result,u.time + 1 + v.time⟩

def fromPulse {X : Type} (u : Pulse X) : Measured X := ⟨u.val,u.time⟩

def publish (o : Order I) (A : Finset I) (p k : I) (s : Wave.State I)
    (d : Wave.Input I K) (J : Finset I) (ψ : I → I) (P : Script I K) :=
  thenRun (P.emit (p,k) [] []) fun L =>
  thenRun (Wave.hand o p k d J ψ P) fun v =>
  fromPulse (Wave.finish o d.board A p k s d.kind J ψ L v)

def start := steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,
  .read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,
  .read,.read,.read,.read,.read,.read,.read,.write,.write,.jump]

theorem publish_exact {J : Finset I} {ψ : I → I} {P : Script I K} (t : ℕ) :
    let w := publish o A p k s d J ψ P
    let q := Wave.store o A p k s d J ψ P
    w.result = q.val ∧ start + t + w.time = Wave.enter + t +
      (P.emit (p,k) [] []).time + (Wave.hand o p k d J ψ P).time + q.time := by
  have h : Wave.enter = start + 2 := rfl
  dsimp only [publish,thenRun,fromPulse,Wave.store]
  exact ⟨rfl,by rw [h]; omega⟩

def act (o : Order I) (A : Finset I) (p k : I) (s : Wave.State I)
    (d : Wave.Input I K) (r : Wave.Note I K) (z : Wave.State I) (n : ℕ) : Prop :=
  d.active ⊆ d.valid ∧
  ∃ J ψ P t, ExecProbe o (symbols d.board) d.active d.valid d.owner p k J ψ P t ∧
    let w := publish o A p k s d J ψ P
    (r,z) = w.result ∧ n = start + t + w.time

theorem act_exact : Wave.Act o A p k s d r z n ↔ act o A p k s d r z n := by
  constructor
  · intro e
    cases e with
    | @done J ψ P t ok q =>
      exact ⟨ok,J,ψ,P,t,q,rfl,(publish_exact _).2.symm⟩
  · rintro ⟨ok,J,ψ,P,t,q,e,rfl⟩
    rw [(publish_exact t).2]
    have h := e.trans (publish_exact t).1
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    dsimp only at a b
    rw [a,b]
    exact .done ok q

end
end FastLDMI.Audit.Reuse
