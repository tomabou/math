import Rank2.OnlineBristle.PollJob

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space UniformForest UniformForest.Queue Internal Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

open Meso.Delay
variable {p t u z h : ℕ} [Fintype I] {Y O : Memory m p}
    {q : Handler m n p a} {M : Code A (Held m n p a)} {s : Sight A Y}
    {f : Tracks O Y} {book : Archive O} {e : I → Line m}
    {y : Bank A (Line m) Unit} {l : Bank A (Line m) I}
    {idx : Select A (Bristle.Index Y)}

@[macro_inline] def pollFF (k : ℕ) (v : Layout Y) (d : OnlineDelay.Access q c t)
    (r : EC M c z) (s₀ : EC s.rows c h)
    (b : FF' idx (indices Y) c (u*(m+1)))
    (finish : ∀ x : Guard (Fresh A Y), ∀ w₀ : Wire, w₀ = x.spec.wire →
      Queue.Panels Y (Ballot.targets Y k) x.spec.panels c 2 →
      FF' (Reserve.pollOn f book (s.pull .fst) e (Bank.pull .fst y)
        (Bank.pull .fst l) x.spec.panels (Ballot.targets Y k))
        (Vote.view Y) c (w*(m+1)))
    (hc : 2*limit m+8 ≤ c) (hh : h+4 ≤ c) :
    FF' (OnlineShelf.pollOn q M s f book e y l idx (Ballot.targets Y k)) (Vote.view Y)
      c (toll u t z w*(m+1)) :=
  Guard.call (P:=fun g : Request A m p n a I =>
    ∀ k, Layout g.Y → OnlineDelay.Access g.q c t →
    EC g.M c z → EC g.s.rows c h → FF' g.r (indices g.Y) c (u*(m+1)) →
    Finish g k c w → 2*limit m+8 ≤ c → h+4 ≤ c →
    FF' (g.run k) (Vote.view g.Y) c (toll u t z w*(m+1))) pollJob
    ⟨Y,O,q,M,s,f,book,e,y,l,idx⟩ k v d r s₀ b finish hc hh

end Rank2.OnlineBristle

