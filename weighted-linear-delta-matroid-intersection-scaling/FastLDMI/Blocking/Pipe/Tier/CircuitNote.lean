import FastLDMI.Blocking.Pipe.Tier.CircuitDisplayed

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

variable {q : Room d} {s : Table q I K} {b₀ b₁ : Memo X I K}
    {Y G : Type} {P : Pad I → Y → Prop} {Q : Pad I → G → Prop}
    {z : Result (Table q I K × Y)}

variable [Fintype X]

variable {xx yy : List (Ack I K)} {rs rt : List (Reply I K)}
    {ord : I → X} {rx : Ack I K} {ry : Reply I K}
    {π : Option (Plan I K)} {τ : Option (LayoutPlan I K)}
    {f : ForkData I X K} {w : Option (X × (I → K))}

variable {ij : ℕ × ℕ} {uv : Sides I}

variable {α β γ : Panel I}


def more (js : List ℕ) : Ack I K → List ℕ
  | .loss n => n::js
  | .win _ => js

def Panel.note (α : Panel I) (r : Ack I K) : Panel I :=
  ⟨α.pad,more α.refs r⟩

theorem Panel.note_size (α : Panel I) (r : Ack I K) : (α.note r).size ≤ α.size+1 := by
  cases r <;> simp [Panel.size,Panel.note,more,Nat.add_assoc]

theorem Panel.Ok.note (h : α.Ok A S L φ) (v : Echo (α.frame S L φ T) α.pad rx ry)
    (k : ∀ U, ry = .loss U → ∃ y, Dye A S L U y) :
    α.Moves (α.note rx) ∧ (α.note rx).Ok A S L φ ∧ Display (α.note rx) A S L φ T rx ry := by
  cases v with
  | win t => exact ⟨.refl _,h,.win t⟩
  | @loss n U u =>
    obtain ⟨y,t⟩ := k U rfl
    have m := α.move_mark n
    refine ⟨m,h.mark u t,Panel.Echo.move (.loss u) m Subset.rfl,?_,?_⟩
    · intro V e;cases e;exact .inr ⟨y,t⟩
    intro V e χ g
    cases e
    exact Panel.marked u g

variable [Fintype I]

theorem advance (a : Guide A S H) (b : Palette A S H ψ)
    (c : (α.frame S L φ (H \ S)).Admits ψ) (g : α.Moves β)
    (r : Display β A S L φ (H \ S) rx ry)
    (t : ∀ U, ry = .loss U → ∃ y, Dye A S H U y)
    {ψ' : I → I} (u : ψ' = ψ ∨ ∃ U, ry = .loss U ∧ ψ' = over (H \ S) ψ U) :
    Palette A S H ψ' ∧ (β.frame S L φ (H \ S)).Admits ψ' := by
  have y : (β.frame S L φ (H \ S)).Admits ψ :=
    fun χ h => c χ ⟨h.1,g.keep _ h.2⟩
  rcases u with rfl|⟨U,e,rfl⟩
  · exact ⟨b,y⟩
  obtain ⟨x,z⟩ := t U e
  exact ⟨b.merge a z,fun χ h => merged b (y χ h) z.sub (r.fixed U e χ h)⟩


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
