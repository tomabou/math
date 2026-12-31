import Rank2.OnlineFrame.Turn

/-! Isolate all source banks behind erased arguments before compiling
the dense update block. Only access procedures are runtime inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Forest.Space Forest.Frame.Padding Numbered
variable (s : Turn I J T) {y : Bank A I J} {z : Bank A (I ⊕ T) J}

variable [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J] [Address T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  [Numbered s.Next] [Listing s.Next] [Numbered J] [Listing J]
  {r : Input A s.Past J}

structure Source (A : Wire) (s : Turn I J T) where
  r : Input A s.Past J
  y : Bank A I J
  z : Bank A (I ⊕ T) J

variable [Ranked s.Next] [Numbered s.Steps] [Listing s.Steps] [Ranked s.Steps] [Ranked J]

@[noinline,nospecialize] def run (g : Guard (Source A s))
    (he : 0 < size s.Next) (L : Labels s.Past J)
    (u : Inputs g.spec.r c b) (v : ∀ i j, EC (g.spec.y i j) c b)
    (w : ∀ i j, EC (g.spec.z i j) c b)
    (hc : 5*b+1600 ≤ c) (hi : Listing.fee s.Next ≤ 32) (hj : Listing.fee J ≤ 32)
    (ht : Listing.fee s.Steps ≤ 32) {K : Type} [Field K] [DecidableEq K]
    (h : K → ℕ) (x : Storage A K) :=
  (busy s he L u v w hc hi hj ht).run h x

@[noinline,nospecialize] def guarded (g : Guard (Source A s))
    (he : 0 < size s.Next) (L : Labels s.Past J)
    (u : Inputs g.spec.r c b) (v : ∀ i j, EC (g.spec.y i j) c b)
    (w : ∀ i j, EC (g.spec.z i j) c b)
    (hc : 5*b+1600 ≤ c) (hi : Listing.fee s.Next ≤ 32) (hj : Listing.fee J ≤ 32)
    (ht : Listing.fee s.Steps ≤ 32) :
    FF' (s.update L g.spec.r g.spec.y g.spec.z) readNames (c+64) (size s.Next+142) where
  run h x := OnlineFrame.run s g he L u v w hc hi hj ht h x
  ok := (busy s he L u v w hc hi hj ht).ok
  same := (busy s he L u v w hc hi hj ht).same

@[macro_inline] def repaired
    (he : 0 < size s.Next) (L : Labels s.Past J)
    (u : Inputs r c b) (v : ∀ i j, EC (y i j) c b) (w : ∀ i j, EC (z i j) c b)
    (hc : 5*b+1600 ≤ c) (hi : Listing.fee s.Next ≤ 32) (hj : Listing.fee J ≤ 32)
    (ht : Listing.fee s.Steps ≤ 32) :
    FF' (s.update L r y z) readNames (c+64) (size s.Next+142) :=
  Guard.call (P:=fun g : Source A s => Inputs g.r c b →
      (∀ i j, EC (g.y i j) c b) → (∀ i j, EC (g.z i j) c b) →
      FF' (s.update L g.r g.y g.z) readNames (c+64) (size s.Next+142))
    (fun g u v w => guarded s g he L u v w hc hi hj ht)
    ⟨r,y,z⟩ u v w

end Rank2.OnlineFrame
