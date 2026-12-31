import Rank2.UniformForest.Hearing

/-! Keep source matrices, implicit finite domains and logical trees
out of the executable representation of the hearing. -/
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


structure Spec (A : Wire) (m p : ℕ) where
  Y : Memory m p
  J : Journal Y
  H : Draft.Shape J
  I : Type
  [fin : Fintype I]
  q : Circuit.Reader A (Key m (Channel p) Unit)
  f : I → Fin p
  r : Bank A (Line m) I
  L : Draft.Families A H.draft
  Q : Depot A m (Channel p) Unit

attribute [instance] Spec.fin

def Seminar (c b e j w : ℕ) (D : Sheet m) (x : Activation.Spots m p)
    (l : Bits m) (F : Scan.Frames m) (a : Spec A m p) :=
  Active (H:=a.H) a.L c w → Reader a.q c j → Activation.Inlet a.f a.r c b →
  24+b+w ≤ c → 256 ≤ c → Describes D a.Y → x.Model a.H.spot →
  Decoded a.H.draft F → (∀ i, l.get i = a.H.draft.D i) → Display a.Q c e →
  FF' (Draft.hear a.H a.q a.f a.r a.L a.Q) Ruling.view c (fee m e)

@[noinline] def execute {K : Type} [Field K] [DecidableEq K]
    (a : Guard (Spec A m p))
    (ha : Active (H:=a.spec.H) a.spec.L c w)
    (tx : Reader a.spec.q c j) (v : Activation.Inlet a.spec.f a.spec.r c b)
    (h₁ : 24+b+w ≤ c) (h₂ : 256 ≤ c)
    (hd : Describes D a.spec.Y) (hx : x.Model a.spec.H.spot)
    (hf : Decoded a.spec.H.draft F) (hl : ∀ i, l.get i = a.spec.H.draft.D i)
    (q₀ : Display a.spec.Q c e) (h : K → ℕ) (y : Storage A K) :=
  (hearing ha tx v h₁ h₂ hd hx hf hl q₀).run h y

@[noinline] def program (c b e j w : ℕ) (D : Sheet m) (x : Activation.Spots m p)
    (l : Bits m) (F : Scan.Frames m) (a : Guard (Spec A m p)) :
    Seminar c b e j w D x l F a.spec :=
  fun ha tx v h₁ h₂ hd hx hf hl q₀ =>
    { run := execute a ha tx v h₁ h₂ hd hx hf hl q₀
      ok := (hearing ha tx v h₁ h₂ hd hx hf hl q₀).ok
      same := (hearing ha tx v h₁ h₂ hd hx hf hl q₀).same }

@[macro_inline] def session (ha : Active (H:=H) L c w) (tx : Reader q c j)
    (v : Activation.Inlet f r c b) (h₁ : 24+b+w ≤ c) (h₂ : 256 ≤ c)
    (hd : Describes D Y) (hx : x.Model H.spot) (hf : Decoded H.draft F)
    (hl : ∀ i, l.get i = H.draft.D i) (q₀ : Display Q c e) :
    FF' (Draft.hear H q f r L Q) Ruling.view c (fee m e) :=
  Guard.call (P:=Seminar c b e j w D x l F) (program c b e j w D x l F)
    (Spec.mk Y J H I q f r L Q) ha tx v h₁ h₂ hd hx hf hl q₀

end Screening
end Rank2.UniformForest
