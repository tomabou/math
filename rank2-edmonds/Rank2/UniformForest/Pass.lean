import Rank2.UniformForest.Shape

/-! Execute the complete pre-screening from the physical journal,
old pointers, and service implementations. All logical selectors,
source programs and index sets are proof-only. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {Y : Memory m p} {J : Journal Y} {S : Y.Stamps} {L : Expansion m p}
    {A : Wire} {c d : ℕ} {D : Sheet m}
variable {T : Rebuild.Task A d m p} {G : Rebuild.Kit d m}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {E : Support m} {s : Pointers E p} {x : Activation.Spots m p}
    {u : Mail m p} {law : Law J}

structure Spec (A : Wire) (d m p : ℕ) where
  Y : Memory m p
  J : Journal Y
  law : Law J
  T : Rebuild.Task A d m p
  G : Rebuild.Kit d m
  E : Support m
  s : Pointers E p
  I : Type
  [fin : Fintype I]
  f : I → Fin p
  r : Bank A (Line m) I

attribute [instance] Spec.fin

def Pass (c b w : ℕ) (D : Sheet m) (x : Activation.Spots m p)
    (u : Mail m p) (l : Spec A d m p) :=
    Activation.Machine l.G c → Activation.Desk l.T c b →
    Display l.T.depot c w → Activation.Inlet l.f l.r c b →
    Describes D l.Y → x.Model l.s → Holds l.J u → 256 ≤ c →
    FF' (Rebuild.shape l.G l.J l.T l.s l.f l.r)
      (Packet.shape (law:=l.law) (s:=l.s) (f:=l.f)) (factor c) (overhead m b w)

@[noinline] def execute {K : Type} [Field K] [DecidableEq K]
    (l : Guard (Spec A d m p))
    (a : Activation.Machine l.spec.G c) (t : Activation.Desk l.spec.T c b)
    (q : Display l.spec.T.depot c w) (z : Activation.Inlet l.spec.f l.spec.r c b)
    (hd : Describes D l.spec.Y) (hx : x.Model l.spec.s) (hu : Holds l.spec.J u)
    (hc : 256 ≤ c) (h : K → ℕ) (v : Storage A K) :=
  (shape a t q z hd hx l.spec.law hu hc).run h v

@[noinline] def program (c b w : ℕ) (D : Sheet m) (x : Activation.Spots m p)
    (u : Mail m p) (l : Guard (Spec A d m p)) : Pass c b w D x u l.spec :=
  fun a t q z hd hx hu hc =>
    { run := execute l a t q z hd hx hu hc
      ok := (shape a t q z hd hx l.spec.law hu hc).ok
      same := (shape a t q z hd hx l.spec.law hu hc).same }

@[macro_inline] def online (a : Activation.Machine G c) (t : Activation.Desk T c b)
    (q : Display T.depot c w) (z : Activation.Inlet f r c b)
    (hd : Describes D Y) (hx : x.Model s) (law : Law J) (hu : Holds J u)
    (hc : 256 ≤ c) :
    FF' (Rebuild.shape G J T s f r)
      (Packet.shape (law:=law) (s:=s) (f:=f)) (factor c) (overhead m b w) :=
  Guard.call (P:=Pass c b w D x u) (program c b w D x u)
    (Spec.mk Y J law T G E s I f r) a t q z hd hx hu hc

end Exterior
end Rank2.UniformForest
