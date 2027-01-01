import FastLDMI.Blocking.Pipe.Scalar.Release

/-! Only an ideal prefix is transferred to the physical transducers. Their ordinary total checkpoint schedule will then handle overreads and stop even on a malformed suffix. -/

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

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

theorem Sim.trace (h : Sim p q f₀ g₀ r₀) (run : Row p s xs ys win bill)
    (r : r₀ s y₀) (u : us.map f₀ = xs) :
    ∃ zs, zs.map g₀ = ys ∧ Row q y₀ us zs win bill := by
  induction run generalizing us y₀ with
  | wait e =>
    obtain ⟨v,hv,_⟩ := h.need r e
    have a : us = [] := List.map_eq_nil_iff.mp u
    subst us
    exact ⟨[],rfl,.wait hv⟩
  | take e _ ih =>
    obtain ⟨v,hv,rv⟩ := h.need r e
    cases us with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨rfl,d⟩ := List.cons.inj u
      obtain ⟨zs,p,z⟩ := ih (rv x) d
      exact ⟨zs,p,.take hv z⟩
  | give e _ ih =>
    obtain ⟨a,b,d,rfl,c⟩ := h.give r e
    obtain ⟨zs,f,z⟩ := ih c u
    refine ⟨a.message.toList ++ zs,?_,.give d z⟩
    simp [relayPulse,f]
    cases a.message <;> rfl
  | hit e m =>
    obtain ⟨a,b,d,rfl,c⟩ := h.give r e
    have k : us = [] := List.map_eq_nil_iff.mp u
    subst us
    cases t : a.message with
    | none => simp [relayPulse,t] at m
    | some y => exact ⟨[y],by simpa [relayPulse,t] using m,.hit (e:=a) d t⟩

def Fits (f : P → P) (a b : Assembly I P) :=
  ∀ ⦃xs us win bill⦄, Test a xs win bill → us.map f = xs → Test b us win bill

theorem Fits.same (a : Assembly I P) : Fits id a a := by
  intro xs us win bill h d
  simpa using (d ▸ h : Test a (us.map id) win bill)

theorem Fits.mountSim (d : Fits g₀ b₀ b₁) (h : Sim p q f₀ g₀ r₀)
    (r : r₀ s y₀) : Fits f₀ (mount p s b₀) (mount q y₀ b₁) := by
  intro xs us win bill run u
  cases run with
  | through v z =>
    obtain ⟨zs,dz,w⟩ := h.trace v r u
    exact mount_test w (d z dz)

theorem Fits.common (d : Fits id b₀ b₁) (p : Driver I P Q R) (s : R) :
    Fits id (mount p s b₀) (mount p s b₁) :=
  d.mountSim (.refl p) rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
