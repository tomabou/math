import Rank2.OnlineStrips.Enter

/-! The runtime presentation of a pivot type can be supplied even
when the logical lane is opaque. Only product widths and the actual
enumeration reach the machine implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

structure Girder (I : Type) (key : Address I) where
  fin : Fintype I
  dec : DecidableEq I
  addr : Address I
  correct : addr = key
  listing : @Listing I addr
  fee : @Listing.fee I addr listing ≤ 32

structure Port (A : Wire) (m p t a : ℕ) (I : Type) [Fintype I] where
  Y : Memory m p
  Z : Memory m p
  e : I → Line m
  q : Fin t → Line m
  plan : Renovate Y Z e q
  curtain : Curtain Y e
  cloth : Code A curtain.wire
  main : Code A (Mat I (Line m))
  fresh : Code A (Mat (I ⊕ Fin t) (Line m))
  left : Code A (Mat (Line m) (Line a))
  right : Code A (Mat (Line a) (Line m))
  core : Bank A (Line m) (Line m)

variable {t : ℕ} [Fintype I] [Address I] [DecidableEq I]

structure Feed (z : Port A m p t a I) (c b : ℕ) where
  old : Ready z.curtain
  x : Layout z.Y
  y : Layout z.Z
  cols : Columns (Sum.elim z.e z.q)
  cloth : EC z.cloth c b
  main : EC z.main c b
  fresh : EC z.fresh c b
  left : EC z.left c b
  right : EC z.right c b
  core : ∀ i j, EC (z.core i j) c b
  rows : Fintype.card (I ⊕ Fin t) ≤ 2*m
  span : Address.span (I ⊕ Fin t) ≤ 16*(m+1)
  room : 5*b+2*levels m+2048 ≤ c

abbrev Answer (z : Port A m p t a I) (B : Bool) (c : ℕ) :=
  FF' (Curtain.renew B z.curtain z.cloth z.plan
    (Code.get z.main) (Code.get z.fresh) (Code.get z.left) (Code.get z.right) z.core)
    (resume (A:=A)) (fuel m c) 2048

abbrev Switch (A : Wire) (m p t a c b : ℕ) (I : Type)
    [Fintype I] [Address I] [DecidableEq I] :=
  ∀ (z : Guard (Port A m p t a I)), Feed z.spec c b →
    ∀ B : Bool, Answer z.spec B c

@[noinline,nospecialize] def direct (A : Wire) (m p t a c b : ℕ)
    (I : Type) [Fintype I] [Address I] [DecidableEq I]
    [Listing I] (h : Listing.fee I ≤ 32) : Switch A m p t a c b I := by
  intro z r B
  exact enter (r:=z.spec.plan) (s:=z.spec.curtain) (v:=z.spec.cloth)
    (main:=z.spec.main) (next:=z.spec.fresh) (left:=z.spec.left)
    (right:=z.spec.right) (core:=z.spec.core) B
    r.old r.x r.y r.cols r.cloth r.main r.fresh r.left r.right r.core
    r.rows r.span h r.room

@[macro_inline] def shut (z : Guard (Port A m p t a I)) :
    Answer z.spec false c := by
  have h : 0 < fuel m c := by unfold fuel;omega
  unfold Answer Curtain.renew
  rw [ite_eq_right Bool.false_ne_true]
  exact (FF'.send (view:=resume (A:=A) (Y:=z.spec.Z)
    (e:=Sum.elim z.spec.e z.spec.q))
    (V:=fun u : Curtain z.spec.Z (Sum.elim z.spec.e z.spec.q) => u.wire) none
    (EC.pair (EC.flag false h) (EC.flag false h))).mono le_rfl (by decide)

/-- Branch before constructing any finite range for a width that
will be unused in the batched regime. -/
@[noinline,nospecialize] def dispatch (A : Wire) (m p t a c b : ℕ)
    (I : Type) [Fintype I] [Address I] [DecidableEq I]
    [Listing I] (h : Listing.fee I ≤ 32) : Switch A m p t a c b I := by
  intro z r B
  cases B with
  | true => exact direct A m p t a c b I h z r true
  | false => exact shut z

@[macro_inline] def tune (A : Wire) (m p t c b : ℕ) (g : Girder I inferInstance)
    (count : ℕ) (h : count=a) : Switch A m p t a c b I := by
  let k := @dispatch A m p t count c b I g.fin g.addr g.dec g.listing g.fee
  have hf : g.fin = (inferInstance : Fintype I) := Subsingleton.elim _ _
  have hd : g.dec = (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  have he : @Switch A m p t count c b I g.fin g.addr g.dec = Switch A m p t a c b I := by
    rw [h,hf,hd,g.correct]
  exact Eq.mp he k

@[macro_inline] def runFeed (g : Girder I inferInstance)
    (count : ℕ) (h : count=a)
    {z : Port A m p t a I} (r : Feed z c b) (B : Bool) :
    Answer z B c :=
  Guard.call (P:=fun z : Port A m p t a I =>
      Feed z c b → ∀ B : Bool, Answer z B c)
    (tune A m p t c b g count h) z r B
end Rank2.OnlineStrips
