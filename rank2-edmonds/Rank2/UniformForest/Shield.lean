import Rank2.UniformForest.Desk

/-! A closed compiler boundary. No wire, source code or logical
pivot function is supplied to the evaluator as runtime data. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest Online
namespace Activation
open Rebuild
variable {A : Wire} {c d : ℕ}
    {M : Memory m p} {T : Task A d m p} {D : Sheet m}
    {E : Support m} {pins : Pointers E p} {a : Spots m p}
    {G : Kit d m} {r : Bank A (Line m) (Fin n)} {e : Fin n → Fin p}

structure Config (A : Wire) (d m p n : ℕ) where
  Y : Memory m p
  G : Kit d m
  T : Task A d m p
  E : Support m
  pins : Pointers E p
  r : Bank A (Line m) (Fin n)
  e : Fin n → Fin p

def Processor (D : Sheet m) (a : Spots m p) (c b : ℕ) (x : Config A d m p n) :=
  Machine x.G c → Desk x.T c b → PanelData x.e x.r c b →
  Describes D x.Y → a.Model x.pins →
  FF' (panel x.G x.Y x.T x.pins x.e x.r)
      (Stamp.view (M:=x.Y) (pins:=x.pins) (e:=x.e)) c (98*m+3*b+680)

@[noinline] def execution {K : Type} [Field K] [DecidableEq K]
    (D : Sheet m) (a : Spots m p) (c b : ℕ) (g : Guard (Config A d m p n))
    (x : Machine g.spec.G c) (t : Desk g.spec.T c b)
    (u : PanelData g.spec.e g.spec.r c b)
    (hd : Describes D g.spec.Y) (ha : a.Model g.spec.pins)
    (h : K → ℕ) (r : Storage A K) := (runPanel x t u hd ha).run h r

@[noinline] def executor (D : Sheet m) (a : Spots m p) (c b : ℕ)
    (g : Guard (Config A d m p n)) : Processor D a c b g.spec :=
  fun x t u hd ha =>
  { run := fun h r => execution D a c b g x t u hd ha h r
    ok := (runPanel x t u hd ha).ok
    same := (runPanel x t u hd ha).same }

@[macro_inline] def drive (x : Machine G c) (t : Desk T c b)
    (u : PanelData e r c b) (hd : Describes D M) (ha : a.Model pins) :
    FF' (panel G M T pins e r)
      (Stamp.view (M:=M) (pins:=pins) (e:=e)) c (98*m+3*b+680) :=
  Guard.call (P:=Processor D a c b) (executor D a c b)
    (Config.mk M G T E pins r e) x t u hd ha

end Activation
end Rank2.UniformForest
