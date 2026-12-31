import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.DyeCycle
import Rank2.Large.Colour

/-! A price pass and a two-pass approximate coloring. No phase lists are
allocated eagerly. The owner tables start as constant read-only functions. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

variable {u : Engine n I E s}

@[macro_inline] def phases (e : EC u k 0) (S : Finset E) (f d : ℕ) (l : Reader E ℕ)
    (o : OwnerMap n I E) (r : ℕ) (he : 0<Fintype.card E)
    (hc : k+5*charge n I E ≤ c := by decide) :
    EF' (Paint.phases u S f d l.view o.view r) register c 1 := by
  refine descend (P:=fun f => ∀ d (l : Reader E ℕ) (o : OwnerMap n I E) r,
      EF' (Paint.phases u S f d l.view o.view r) register c 1)
    (fun _ _ l o r => EF'.ret (view:=register) (l,o,r))
    (fun _ go d l o r => ?_) f d l o r
  unfold charge at hc
  rw [Paint.phases]
  let m := c-(3*fee I+6*fee E+44)
  refine EF'.visit (cycle (c:=m) e S d l o r (by unfold m charge;omega)) ?_
    (AtLeast.weaken (cycle_paid _ _ _ _ _ _) he) (by unfold m;omega)
  exact fun w => go () (d+1) w.1 w.2.1 w.2.2

@[macro_inline] def paintRaw (e : EC u k 0) (S : Finset E) (f g : ℕ) (he : 0<Fintype.card E)
    (hc : k+5*charge n I E ≤ c := by decide) :
    EF' (Paint.paint u S f g) register c 3 := by
  rw [Paint.paint]
  refine EF'.bind (a:=1) (b:=1)
    (phases e S f 1 (Reader.const 0) (Reader.const none) 0 he hc) ?_
  exact fun w => phases e S g (1+f) w.1 w.2.1 w.2.2 he hc

set_option maxHeartbeats 215000 in
@[noinline, nospecialize] def paintExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Engine n I E s))
    (e : EC guarded.spec k 0) (S : Finset E) (f g : ℕ) (he : 0<Fintype.card E)
    (hc : k+5*charge n I E ≤ c)
    (height : K → ℕ) (data : Storage (Paint.Book n I E s) K) :=
  (paintRaw e S f g he hc).run height data

@[noinline, nospecialize] def paintJob (guarded : Guard (Engine n I E s))
    (e : EC guarded.spec k 0) (S : Finset E) (f g : ℕ) (he : 0<Fintype.card E)
    (hc : k+5*charge n I E ≤ c) :
    EF' (Paint.paint guarded.spec S f g) register c 3 :=
  { run := fun height data => paintExec guarded e S f g he hc height data
    ok := (paintRaw e S f g he hc).ok
    same := (paintRaw e S f g he hc).same }

@[macro_inline] def paint (e : EC u k 0) (S : Finset E) (f g : ℕ) (he : 0<Fintype.card E)
    (hc : k+5*charge n I E ≤ c := by decide) :
    EF' (Paint.paint u S f g) register c 3 :=
  Guard.call (P:=fun v : Engine n I E s =>
      EC v k 0 → EF' (Paint.paint v S f g) register c 3)
    (fun v e => paintJob v e S f g he hc)
    (u) e

end Rank2.Online.Batch.Dye
