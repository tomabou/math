import Rank2.UniformForest.InteriorCargo
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue
variable {l : Layout Y} {o : Report Y} {s : Pointers Y.forest.active p}
    {X : Code A (Point m)}


structure Ticket (o : Report Y) where
  proposal : Book o
  output : Travel.Result Y

noncomputable def Ticket.view (A : Wire) (b : Ticket o) : o.view.Ticket :=
  ⟨b.proposal.view A,b.output.view⟩

namespace Binder
structure Finish (z : Guard (Binder A m d p)) (o : Report z.spec.Y)
    (hd : 15 ≤ d) (E : Engine d m (Channel p)) (depth maxTests : ℕ)
    (l₀ : Travel.Rules m p) (c N w : ℕ) where
  run : ∀ b₀ : Book o, ∀ W : Wire, W = (b₀.view A).long.wire →
    Cargo z o b₀ hd c →
    FF' (Retry.batch hd E z.spec.Y.forest Board.live o.view.scale depth maxTests
        (.seq .fst z.spec.Z) (z.spec.q.pull .fst) l₀
        ((b₀.view A).jobs z.spec.X hd z.spec.Z z.spec.q.center))
        (Travel.Result.view (Y:=z.spec.Y)) N w

variable (z : Guard (Binder A m d p))
    (h : ∀ k hk, OnlineAssets.Service (z.spec.g k hk) c t)
    (v : Reader z.spec.q.base c a) (e : EC z.spec.Z c a)
    (x : EC z.spec.q.center c a)
    (l : Layout z.spec.Y) (o : Report z.spec.Y)
    (u : Lists l o) (pin : Pins z.spec.X)
    (hd : 15 ≤ d) (hc : 65536+4*a ≤ c)
    (ha : a+2*levels m+48 ≤ c)
    {E : Engine d m (Channel p)}
    {l₀ : Travel.Rules m p}
    {N scale maxTests depth : ℕ}
    (b₀ : Book o)

    (f : Finish z o hd E depth maxTests l₀ c N w)
    (hf : c+3 ≤ N)

abbrev allowance (m t a w : ℕ) := Book.budget m t a+
  ((w+bag m+1)+1024*(m+1)+1+2+1)+1

@[macro_inline] def travel :
    FF' (Visit.travel o.view z.spec.X hd z.spec.Z z.spec.q z.spec.g E depth maxTests l₀)
      (Ticket.view (o:=o) A) N (allowance m t a w) := by
  refine ((issue z h v e l o u pin hd hc).mono hf le_rfl).bind ?_
  intro ticket
  refine FF'.bind (b':=2) (view:=Travel.Result.view (Y:=z.spec.Y)) ?_ ?_
  · refine Balanced.withWire (γ:=fun i => id (α:=Proofs o i))
      (Crate.plan u) (Crate.length o) A (Deltas o)
      (fun i => Point (l.road i.val).size) (fun i => congrArg Point (Crate.component u i)) ?_
    intro W hw
    have hW : W=(ticket.view A).long.wire := by
      rw [Book.view,Crate.sealedView_eq]
      exact hw ticket.long
    exact FF'.charge _ (charge z e x l o u pin hd hc ha ticket)
      (f.run ticket W hW (prepare z e x l o u pin hd hc ha ticket))
  exact fun r => FF'.send (view:=Ticket.view A) (⟨ticket,r⟩ : Ticket o) EC.arg

end Binder
end Rank2.UniformForest.Interior
