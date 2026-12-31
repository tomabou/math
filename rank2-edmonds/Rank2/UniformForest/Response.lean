import Rank2.UniformForest.Ruling

/-! Guarded deferred-answer service for a previously screened draft. -/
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


structure Area (A : Wire) (m p : ℕ) where
  Y : Memory m p
  J : Journal Y
  P : Draft J
  Q : Depot A m (Channel p) Unit

def Poll (c e : ℕ) (y : Directory m) (a : Area A m p) :=
  Display a.Q c e → ∀ t : Bundle a.P, Directory.Table a.P y → 256 ≤ c →
    FF' (Draft.finish a.Q (translate t)) read c (153*m+e+204)

@[noinline] def answerRun {K : Type} [Field K] [DecidableEq K]
    (a : Guard (Area A m p))
    (q : Display a.spec.Q c e) (t : Bundle a.spec.P)
    (hy : Directory.Table a.spec.P y) (hc : 256 ≤ c)
    (h : K → ℕ) (v : Storage A K) :=
  (finish q t hy hc).run h v

@[noinline] def answerImpl (c e : ℕ) (y : Directory m) (a : Guard (Area A m p)) :
    Poll c e y a.spec :=
  fun q t hy hc =>
    { run := answerRun a q t hy hc
      ok := (finish q t hy hc).ok
      same := (finish q t hy hc).same }

@[macro_inline] def respond (q : Display Q c e) (t : Bundle P)
    (hy : Directory.Table P y) (hc : 256 ≤ c) :
    FF' (Draft.finish Q (translate t)) read c (153*m+e+204) :=
  Guard.call (P:=Poll c e y) (answerImpl c e y) (Area.mk Y J P Q) q t hy hc

end Screening
end Rank2.UniformForest
