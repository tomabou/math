import Rank2.OnlineBatch.Residual
import Rank2.OnlineBatch.Arrival

/-! Deliver all rows in a named subset to all banks. The outer view
shares the generated slots and reads the pivot sets by balanced paths. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Residual
variable {E I U B : Type} [Fintype E] [Fintype I] [Address E] [Address I]
    [DecidableEq E] [Listing E] [Listing I]
    {A : Wire} {a b k c s : ℕ} {m : MM.Product E I (Fin s)} {D : Deck A E U}

omit [Listing E] [Listing I] [Address I] in
theorem delivery_price (m : MM.Product E I (Fin s)) (δ : E → I) (D : Deck A E U)
    (l : List U) (J : Finset E) (hE : 0 < Fintype.card E) :
    Toll (deliver m δ D l J) l.length := by
  induction l generalizing J with
  | nil => exact Toll.ret _
  | cons i l ih =>
    rw [deliver,List.length_cons]
    exact Toll.weaken (Toll.bind (arrival_price m δ D i J) ih) (by omega)

def sendFee (E I : Type) [Address E] [Address I] [Listing E] [Listing I] (k b : ℕ) :=
  3*fee E+fee I+2*k+b+52

structure Parcel (A : Wire) (E I U : Type) [Fintype E] [Fintype I] (s : ℕ) where
  deck : Deck A E U
  prod : MM.Product E I (Fin s)

@[macro_inline] def Panel.deliverRaw (t : Panel D c a k b) (e : EC m c 0)
    (δ : E → I) (l : List U) (J : Finset E) (hE : 0 < Fintype.card E)
    (hc : 2*fee E+fee I+a+68 ≤ c := by decide) :
    EF (Residual.deliver m δ D l J) (c+sendFee E I k b) 1 :=
  descendList (P:=fun r => ∀ H, EF (Residual.deliver m δ D r H) (c+sendFee E I k b) 1)
    (fun _ H => by rw [Residual.deliver];exact EF.ret _)
    (fun i _ next H => by
      rw [Residual.deliver]
      exact EF'.visit (t.arrival e δ i H hc) (fun H' => next () H')
        (AtLeast.weaken (Toll.finish (arrival_price _ _ _ _ _)) hE)
        (by unfold sendFee;omega)) l J

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def Panel.deliverExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Parcel A E I U s))
    (t : Panel guarded.spec.deck c a k b) (e : EC guarded.spec.prod c 0)
    (δ : E → I) (l : List U) (J : Finset E) (hE : 0 < Fintype.card E)
    (hc : 2*fee E+fee I+a+68 ≤ c)
    (height : K → ℕ) (data : Storage (Both (Cache.Tape E I s) A) K) :=
  (Panel.deliverRaw t e δ l J hE hc).run height data

@[noinline, nospecialize] def Panel.deliverJob (guarded : Guard (Parcel A E I U s))
    (t : Panel guarded.spec.deck c a k b) (e : EC guarded.spec.prod c 0)
    (δ : E → I) (l : List U) (J : Finset E) (hE : 0 < Fintype.card E)
    (hc : 2*fee E+fee I+a+68 ≤ c) :
    EF (Residual.deliver guarded.spec.prod δ guarded.spec.deck l J) (c+sendFee E I k b) 1 :=
  { run := fun height data => Panel.deliverExec guarded t e δ l J hE hc height data
    ok := (Panel.deliverRaw t e δ l J hE hc).ok
    same := (Panel.deliverRaw t e δ l J hE hc).same }

@[macro_inline] def Panel.deliver (t : Panel D c a k b) (e : EC m c 0)
    (δ : E → I) (l : List U) (J : Finset E) (hE : 0 < Fintype.card E)
    (hc : 2*fee E+fee I+a+68 ≤ c := by decide) :
    EF (Residual.deliver m δ D l J) (c+sendFee E I k b) 1 :=
  Guard.call (P:=fun g : Parcel A E I U s =>
      Panel g.deck c a k b → EC g.prod c 0 → EF (Residual.deliver g.prod δ g.deck l J) (c+sendFee E I k b) 1)
    (fun g t e => Panel.deliverJob g t e δ l J hE hc)
    (Parcel.mk D m) t e

variable [Address U]

@[macro_inline] def Panel.portion (t : Panel D c a k b) (e : EC m c 0)
    (δ : E → I) (F : Finset U) (J : Finset E) (hE : 0 < Fintype.card E)
    (hc : 2*fee E+fee I+a+68 ≤ c := by decide) :
    EF (Residual.deliver m δ D (ordered F) J) (c+sendFee E I k b+1) 3 := by
  refine EF'.subset F ?_ ?_
  · intro l hl
    rw [← hl]
    exact t.deliver e δ l J hE hc
  rw [← length_ordered]
  exact delivery_price _ _ _ _ _ hE

variable [Fintype B] [Address B] [Listing B] [DecidableEq B]

@[macro_inline] def Panel.installRaw (t : Panel D c a k b) (e : EC m c 0)
    (δ : E → I) (F : Finset U) (J : Slots B (Finset E)) (hE : 0 < Fintype.card E)
    (hc : 2*fee E+fee I+a+68 ≤ c := by decide) :
    EF' (Bank.install m δ D F (Slots.view id J)) (Slots.view id)
      (c+sendFee E I k b+limit (Fintype.card B)+fee B+20) (1+fee B+1+1) := by
  exact (EF'.manyFrom
    (q:=fun i => Residual.deliver m δ D (ordered F) (Slots.view id J i))
    (f:=id) J (fun i =>
      EF'.pull (p:=Residual.deliver m δ D (ordered F)) (v:=id) J i
        (fun H => t.portion e δ F H hE hc)) (by omega)).mono (by omega) le_rfl

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def Panel.installExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Parcel A E I U s))
    (t : Panel guarded.spec.deck c a k b) (e : EC guarded.spec.prod c 0)
    (δ : E → I) (F : Finset U) (J : Slots B (Finset E)) (hE : 0 < Fintype.card E)
    (hc : 2*fee E+fee I+a+68 ≤ c)
    (height : K → ℕ) (data : Storage (Both (Bank.Sheet B E I s) A) K) :=
  (Panel.installRaw t e δ F J hE hc).run height data

@[noinline, nospecialize] def Panel.installJob (guarded : Guard (Parcel A E I U s))
    (t : Panel guarded.spec.deck c a k b) (e : EC guarded.spec.prod c 0)
    (δ : E → I) (F : Finset U) (J : Slots B (Finset E)) (hE : 0 < Fintype.card E)
    (hc : 2*fee E+fee I+a+68 ≤ c) :
    EF' (Bank.install guarded.spec.prod δ guarded.spec.deck F (Slots.view id J)) (Slots.view id)
      (c+sendFee E I k b+limit (Fintype.card B)+fee B+20) (1+fee B+1+1) :=
  { run := fun height data => Panel.installExec guarded t e δ F J hE hc height data
    ok := (Panel.installRaw t e δ F J hE hc).ok
    same := (Panel.installRaw t e δ F J hE hc).same }

@[macro_inline] def Panel.install (t : Panel D c a k b) (e : EC m c 0)
    (δ : E → I) (F : Finset U) (J : Slots B (Finset E)) (hE : 0 < Fintype.card E)
    (hc : 2*fee E+fee I+a+68 ≤ c := by decide) :
    EF' (Bank.install m δ D F (Slots.view id J)) (Slots.view id)
      (c+sendFee E I k b+limit (Fintype.card B)+fee B+20) (1+fee B+1+1) :=
  Guard.call (P:=fun g : Parcel A E I U s =>
      Panel g.deck c a k b → EC g.prod c 0 → EF' (Bank.install g.prod δ g.deck F (Slots.view id J)) (Slots.view id)
      (c+sendFee E I k b+limit (Fintype.card B)+fee B+20) (1+fee B+1+1))
    (fun g t e => Panel.installJob g t e δ F J hE hc)
    (Parcel.mk D m) t e

end Rank2.Online.Batch
