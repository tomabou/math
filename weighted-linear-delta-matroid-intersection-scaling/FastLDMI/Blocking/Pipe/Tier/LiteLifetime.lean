import FastLDMI.Blocking.Pipe.Tier.LiteTrack

/-! Preservation through control-only decisions, orientation and search-stack returns. -/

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

variable {sl : Lane I K} {r : ContextA I K} {s : Front I X K}
    {w : Zone I X K} {m : ActiveTape X I K} {p : TaskB I X K}
    {f : Face I X K} {h : TrailB I X K} {tk : Chit I X K} {z : Shipment I X K}
    {v : Cursor I X K} {l : Packet I X K}

variable [Fintype I] [Fintype X]

theorem Mobile.exit (u : Mobile c T A p) (v : Forward c T m) (sk : Bool) :
    Care c T A (onExit p m sk) := by
  unfold onExit
  split <;> exact ⟨v,u,empty_subset _⟩

theorem Mobile.choose (u : Mobile c T A p) (v : Forward c T m) :
    Care c T A (chooseB c p m p.face.left (p.face.right c)) := by
  unfold chooseB
  split
  · exact u.exit v _
  split
  next e =>
    split
    · exact ⟨v,u,v.bound u.scheme u.face e⟩
    exact ⟨v,u⟩
  exact ⟨v,u⟩

theorem Mobile.pivot (u : Mobile c T A p) (v : Forward c T m) (a b : X) :
    Care c T A (orientB c p m a b) := by
  unfold orientB
  split <;> exact ⟨v,u⟩

theorem Mobile.bottom (u : Mobile c T A p) (v : Forward c T m) (L : Finset I) :
    Care c T A (bottomB L c p m) := by
  rw [bottomB]
  split
  · exact u.pivot v _ _
  split
  · exact ⟨v,u,empty_subset _⟩
  exact u.pivot (v.write ..) _ _

theorem Mobile.flat (u : Mobile c T A p) (v : Forward c T m) (L : Finset I) (a b : X) :
    Care c T A (flatB L c p m a b) := by
  unfold flatB
  split
  · exact ⟨v.tie ..,u,empty_subset _⟩
  exact ⟨v.load a b (m.spare.headD a) m.spare.tail,u⟩

theorem Mobile.pop (u : Mobile c T A p) (v : Forward c T m) (sk : Bool)
    (e : X) (hook : Hook I X K) :
    Care c T A (unwound p m sk e hook) := by
  cases hook with
  | stop => exact u.exit v sk
  | resume a t x h => exact ⟨v.tie a e,u⟩
  | tie a b h => exact ⟨v.tie a b,u⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

