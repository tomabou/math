import FastLDMI.Blocking.Pipe.Tier.LiteLifetime

/-! Both opening and revisiting a branch preserve the local screen condition. The operands in the rear pass may be restricted to an arbitrary stock. -/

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

theorem Forward.job (v : Forward c T m) (j : Job I X K) (A : I → I → K) (k : I) :
    Forward c T (j.load A m k) := by
  unfold Job.load
  split
  · exact v
  exact v.write ..

theorem Forward.repay (v : Forward c T m) (z : Option (X × X)) :
    Forward c T (Conveyor.repay m z) := by
  cases z <;> exact v

theorem Mobile.branch (u : Mobile c T A p) (v : Forward c T m)
    (k₀ : k ∈ c.H) (B : I → I → K) :
    Care c T A (branchB B T c p m k) := by
  rw [branchB]
  split
  next j e =>
    exact ⟨v.write ..,u.scheme,Central.start u.scheme k₀ _ _,u.face,k₀,u.tail⟩
  next l a e =>
    have b : Central T l := by have t := u.face;rw [e] at t;exact t
    exact ⟨v.job ..,u.scheme,b.first u.scheme k₀ B,u.face,k₀,u.tail⟩

theorem after_ok (e : Care c T A (.back φ m h U)) (B : I → I → K) :
    Care c T A (afterB B T c φ m U h) := by
  obtain ⟨v,g,q,n⟩ := e
  cases h with
  | stop => exact ⟨v,g.merge cluster_full⟩
  | first f i z h =>
    obtain ⟨b,j,t⟩ := q
    exact ⟨v,g,b.child g j B U c,b,j,n,t⟩
  | second f i z V h =>
    obtain ⟨b,j,l,t⟩ := q
    exact ⟨v.repay _,⟨g,b,t⟩,insert_subset j (union_subset l n)⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

