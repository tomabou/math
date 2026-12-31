import Rank2.UniformForest.Ruling

/-! The first screening pass is independent of the source shape. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Screening

variable {B E : Support m} {A : Wire} {c : ℕ}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {a : Bank A (Line m) Unit} {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {x : Activation.Spots m p} {s : Pointers E p} {d : Road m}
    {G : Tree B} {z : Fin m}

variable {Y : Memory m p} {J : Journal Y} {P : Draft J} {H : Draft.Shape J}
    {D : Sheet m} {l : Bits m} {F : Scan.Frames m} {i : P.Nodes}

variable {y : Directory m} {U : Support m} {t : Bundle P}
open scoped Classical

variable {j e : ℕ} {L : Draft.Families A H.draft} {Q : Depot A m (Channel p) Unit}


structure Header (A : Wire) (m p : ℕ) where
  Y : Memory m p
  J : Journal Y
  H : Draft.Shape J
  I : Type
  [fin : Fintype I]
  q : Circuit.Reader A (Key m (Channel p) Unit)
  f : I → Fin p
  r : Bank A (Line m) I
  L : Draft.Families A H.draft

attribute [instance] Header.fin

def Inspect (c b j w : ℕ) (D : Sheet m) (x : Activation.Spots m p)
    (y : Directory m) (F : Scan.Frames m) (a : Header A m p) :=
  Active (H:=a.H) a.L c w → Reader a.q c j → Activation.Inlet a.f a.r c b →
  24+b+w ≤ c → Describes D a.Y → x.Model a.H.spot →
  Decoded a.H.draft F → Directory.Table a.H.draft y →
  Marks (Draft.review a.H a.q a.f a.r a.L) translate c (m*11+1)

@[noinline] def inspectRun {K : Type} [Field K] [DecidableEq K]
    (a : Guard (Header A m p))
    (ha : Active (H:=a.spec.H) a.spec.L c w)
    (tx : Reader a.spec.q c j) (v : Activation.Inlet a.spec.f a.spec.r c b)
    (h₁ : 24+b+w ≤ c)
    (hd : Describes D a.spec.Y) (hx : x.Model a.spec.H.spot)
    (hf : Decoded a.spec.H.draft F) (hy : Directory.Table a.spec.H.draft y)
    (h : K → ℕ) (u : Storage A K) :=
  (collected ha tx v h₁ hd hx hf hy).run h u

@[noinline] def inspectImpl (c b j w : ℕ) (D : Sheet m) (x : Activation.Spots m p)
    (y : Directory m) (F : Scan.Frames m) (a : Guard (Header A m p)) :
    Inspect c b j w D x y F a.spec :=
  fun ha tx v h₁ hd hx hf hy =>
    { run := inspectRun a ha tx v h₁ hd hx hf hy
      ok := (collected ha tx v h₁ hd hx hf hy).ok
      same := (collected ha tx v h₁ hd hx hf hy).same }

@[macro_inline] def inspect (ha : Active (H:=H) L c w) (tx : Reader q c j)
    (v : Activation.Inlet f r c b) (h₁ : 24+b+w ≤ c)
    (hd : Describes D Y) (hx : x.Model H.spot) (hf : Decoded H.draft F)
    (hy : Directory.Table H.draft y) :
    Marks (Draft.review H q f r L) translate c (m*11+1) :=
  Guard.call (P:=Inspect c b j w D x y F) (inspectImpl c b j w D x y F)
    (Header.mk Y J H I q f r L) ha tx v h₁ hd hx hf hy

end Screening
end Rank2.UniformForest
