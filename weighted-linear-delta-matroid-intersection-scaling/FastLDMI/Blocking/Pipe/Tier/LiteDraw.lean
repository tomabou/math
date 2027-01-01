import FastLDMI.Blocking.Pipe.Tier.LiteAuthorized

/-! A cold slot contains an address, never an unpaid packed row. These are the only two direct slot inspections, at the orientation of a root and at a flat comparison. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {σ : X → X} {l : Packet I X K} {sl : Lane I K}
    {f₀ : Face I X K} {ctx : TrailB I X K} {h₀ : Hook I X K}
    {M M₁ : ActiveTape X I K} {s₀ : TaskB I X K} {src dst : Cursor I X K}
    {p₀ : Physical I X K} {msg : Mail X I K} {tk : Chit I X K}
    {cell : Shipment I X K} {cold : X → Option I} {ps : List (Option I)}
    {μ : List X} {j₀ : Pulse I (Mail X I K)}










variable {l₀ : Locker q I K} {l₁ : Locker rq I K}
    {slot : Station rq I K} {tag₀ : Option X} {sk : Bool} {loan : Option (X × X)}
    {b₀ : Stage w rq} {t₀ : Duty I X K} {gear : Gear I X K}
variable {G C E C₁ E₁ : Finset I} {κ κ₁ : Option I}
    {st₁ : Station rq I K} {p₁ : Physical I X K}
    {u₁ : Locker rq I K} {m₀ : Station.Inbox I K}
namespace Station

def Draw (A : I → I → K) (C : Finset I) (u : X → I → K)
    (cold : X → Option I) (a : X) :=
  ∀ i, cold a = some i → i ∈ C ∧ u a = A i

def Draws (A : I → I → K) (C : Finset I) (u : X → I → K)
    (cold : X → Option I) : (Gear I X K) → Prop
  | .bottom p => Draw A C u cold p.scene.left
  | .flat _ a b => Draw A C u cold a ∧ Draw A C u cold b
  | _ => True

theorem from_vault (f : U ⊆ C) (v : Vault c T A M cold)
    (h : Available T U (cold a)) : Draw A C M.book.val cold a :=
  fun _ q => ⟨f (mem_inter.mp (h _ q)).1,(v.valid _ _ q).2.1⟩

theorem draws (f : U ⊆ C) (v : Sheltered c T A U G cold ps src)
    (H : Finset I) : Draws A C (tape src).book.val cold (Gear.pack H src) := by
  cases src <;> try trivial
  next p M =>
    obtain ⟨l,u,_⟩ := v
    simp only [tape,Gear.pack,Draws,Duty.pack,Scene.left_ok]
    exact from_vault f l u.1.1
  next =>
    obtain ⟨l,_,_,x,y⟩ := v
    exact ⟨from_vault f l x,from_vault f l y⟩

theorem Authorized.draws (h : Authorized w rq C E slot) :
    Draws w.matrix C slot.locker.val slot.cold slot.gear := by
  obtain ⟨p,G,⟨_,u,q,rfl⟩,g,f,_⟩ := h
  unfold Leased at g
  dsimp only [encode]
  rw [q.val]
  exact Station.draws f g.memory _


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

