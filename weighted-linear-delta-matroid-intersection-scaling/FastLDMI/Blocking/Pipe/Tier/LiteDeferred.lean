import FastLDMI.Blocking.Pipe.Tier.LiteDraw

/-! A transmitted pair may carry opaque rows. The routing tag on each such row either arrives pre-funded or triggers the necessary release channel. -/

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

def Due (A : I → I → K) (C : Finset I) (request key : Option I) (x : I → K) :=
  ∀ i, key = some i → (i ∈ C ∨ request = some i) ∧ x = A i

theorem Due.more (u : Due A C κ κ₁ x) (h : C ⊆ E) : Due A E κ κ₁ x := by
  intro i m
  obtain ⟨l,e⟩ := u _ m
  exact ⟨l.imp_left (@h i),e⟩

def Terms (w : Zone I X K) (C : Finset I) (m : (Mail X I K)) (a b : Option I) :=
  Due w.matrix C (postA w.plan w.T m) a m.x ∧
    Due w.matrix C (postB w.plan w.T m) b m.y

theorem terms (f : U ⊆ E) (g : G ⊆ E)
    (v : Sheltered w.plan w.T w.matrix U G cold ps src)
    (k : Gear.pack w.H src = .walk t₀ sk e tag₀ x h₀) :
    Terms w E ⟨(tape src).child,tag₀,e,x,(tape src).book.val e⟩
      (ps.headD none) (cold e) := by
  cases src <;> simp only [Gear.pack] at k <;> try contradiction
  next p M _ _ _ _ _ =>
    cases k
    cases ps with
    | nil => exact False.elim v
    | cons a ps =>
      obtain ⟨m,_,b,t,_⟩ := v
      refine ⟨?_,?_⟩
      · intro i l
        obtain ⟨r,u⟩ := Delayed.release_x (m:=M) (e:=e) (H:=w.H) t m.anti l
        exact ⟨r.imp_left (fun p => union_subset f g p),u⟩
      intro i l
      obtain ⟨r,u⟩ := Vault.release_y (tag:=tag₀) (x:=x) (H:=w.H) m b l
      exact ⟨.inr r,u⟩

theorem Authorized.terms (u : Authorized w rq C E slot) (f : C ⊆ E)
    (k : slot.gear = .walk t₀ sk e tag₀ x h₀) :
    Terms w E ⟨slot.locker.child,tag₀,e,x,slot.locker.val e⟩
      (slot.pending.headD none) (slot.cold e) := by
  obtain ⟨p,G,⟨_,u,q,rfl⟩,g,a,b⟩ := u
  unfold Leased at g
  dsimp only [encode] at k ⊢
  rw [q.val,q.child]
  exact Station.terms (a.trans f) b g.memory k


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

