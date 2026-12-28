import GMP.Queries.Stack.Enter
import GMP.Queries.Stack.Exit

/-!
# Joining two consecutive opening and closing operations

Opening is outside in. Closing is inside out. This ordering prevents
temporary marks produced during either operation from generating
further work at a deeper graph.
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Guide Active)
open Keys (Bit)

variable {A S Z Y : Type} {a d b u l j p : ℕ} {z : Z} {P : Item A → Prop}
  {E : Bridge.Config} {t : Anchor.Test a d A Y} {rate : ℕ → ℕ}
  {g : Guide A d} {f F : Fee} {source : Supply A Z d} {blank : A}
  {wake retire : Stack.Move (Cell (Item A) S) Z}
  {r : S → Prop} {R : Cache (Item A) (Cell (Item A) S)}

def beginLayer (blank : A) (a d : ℕ) (t : Anchor.Test a d A Y) (source : Supply A Z d)
    (wake : Stack.Move (Cell (Item A) S) Z) :=
  chain (enter blank a d t source) (Stack.keep (Item A) (descend A a d wake))

def endLayer (blank : A) (a d : ℕ) (t : Anchor.Test a d A Y)
    (retire : Stack.Move (Cell (Item A) S) Z) :=
  chain (Stack.keep (Item A) (descend A a d retire)) (leave blank a d t)

theorem begin_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate) (hs : Checked Bit source)
    (hw : Checked Bit wake) (blank : A) : Checked Bit (beginLayer blank a d t source wake) :=
  chain_checked (enter_checked sc w hs blank) (keep_checked _ (descend_checked _ _ _ hw))

theorem end_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate)
    (h : Checked Bit retire) (blank : A) : Checked Bit (endLayer blank a d t retire) :=
  chain_checked (keep_checked _ (descend_checked _ _ _ h)) (leave_checked sc w blank)

def startFee (E : Bridge.Config) (a d r j p : ℕ) (f F : Fee) :=
  (enterFee f a d E.h r j p).join (F.through (E.limit a))

def stopFee (E : Bridge.Config) (a r : ℕ) (F : Fee) :=
  (F.through (E.limit a)).join ⟨1,Bridge.closeRate a r⟩

theorem begin_spec (w : Works (viewTest t) rate) (pos : 0 < E.F)
    (src : Provides source blank z E P g f) (bounds : Anchor.Bounded g.fuel g.C g.H l j)
    (cost : b ≤ l*p) (u : ℕ)
    (h : Transition wake (E.capacity a) z z P (Pool.Buffered (E.capacity a) (idle r)) R F) :
    Transition (beginLayer blank a d t source wake) E.M z z P
      (Pool.Buffered E.M (idle (dormant E t r)))
      (Pool.Buffered E.M (Active E t g b u R)) (startFee E a d (rate E.h) j p f F) :=
  (enter_spec w pos src bounds cost (u+F.each) r).chain
    (descend_spec w pos h (le_refl (u+F.each)) g b).keep

theorem end_spec (w : Works (viewTest t) rate) (pos : 0 < E.F)
    (h : Transition retire (E.capacity a) z z P R (Pool.Buffered (E.capacity a) (idle r)) F)
    (le : F.each ≤ u) (blank : A) (g : Guide A d) (b : ℕ) :
    Transition (endLayer blank a d t retire) E.M z z P
      (Pool.Buffered E.M (Active E t g b u R))
      (Pool.Buffered E.M (idle (dormant E t r))) (stopFee E a (rate E.h) F) :=
  (descend_spec w pos h (show 0+F.each ≤ u by omega) g b).keep.chain
    (leave_spec w pos blank g b 0 r z P)

end GMP.Queries.Stack
