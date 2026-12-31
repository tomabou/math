import Rank2.OnlineBatch.Residual
import Rank2.Online.Mount
import Rank2.OnlineBatch.Meter
import Rank2.Large.Initialize

/-! A stack of delayed dictionaries. The return through a pair is
charged at entry, using the visits to the current bank. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {B T E : Type} [Fintype B] [Fintype T] [Fintype E]
    [Address B] [Address T] [Address E] [Listing B] [Listing T] [Listing E]
    [DecidableEq B] [DecidableEq T] [DecidableEq E] {c s m n : ℕ}

omit [Listing B] in
theorem bank_price {r : MM.Product E T (Fin s)} (e : EC r c 0)
    (S R : Reader B (Finset T)) (J : Slots B (Finset E))
    (hc : 2*fee E+fee T+64 ≤ c) :
    Toll (Bank.roll r S.view R.view (Slots.view id J)) (Fintype.card B) := by
  unfold Bank.roll
  refine Toll.weaken (Toll.after (Toll.pre (Toll.many (n:=0) ?_ _)
    (AtLeast.none _)) (fun _ => AtLeast.none _)) (by omega)
  intro i
  exact Toll.left (EF'.passes (offerAt e S R J i hc)) _

abbrev Book (B : Type) [Fintype B] (m n : ℕ) := Series (Slots B (Finset (Line m))) n

def pages : ∀ {n}, Book B m n → MasksAt B m n
  | _,.nil => .nil
  | _,.cons h z => .cons (Slots.view id h) (pages z)

def stepBook {X : Type} {P : ∀ {n}, Series X n → Type 1}
    (z : Unit → P .nil)
    (s : ∀ {n} h (r : Series X n), (Unit → P r) → P (.cons h r)) :
    ∀ {n} (r : Series X n), P r
  | _,.nil => z ()
  | _,.cons h t => s h t (fun _ => stepBook z s t)

def layerFee (m : ℕ) (B T : Type) [Address B] [Address T] [Listing B] [Listing T]
    [Fintype B] := bankFee (Line m) T B + fee B + 64

@[macro_inline] def rollRaw {r : MM.Product (Line m) T (Fin s)}
    (e : EC r c 0) (S R : Reader B (Finset T)) (x : Book B m n)
    (hb : 0 < Fintype.card B) (hc : 2*fee (Line m)+fee T+64 ≤ c := by decide) :
    EF' (Layers.roll r S.view R.view (pages x)) pages (c+layerFee m B T) 1 :=
  stepBook (X:=Slots B (Finset (Line m)))
    (P:=fun {_} y => EF' (Layers.roll r S.view R.view (pages y)) pages (c+layerFee m B T) 1)
    (fun _ => by rw [pages,Layers.roll];exact EF'.ret (view:=pages (B:=B) (m:=m) (n:=0)) .nil)
    (fun {k} h z next => by
      rw [pages,Layers.roll]
      let a := ((bankRoll e S R h hc).left (Mat (Line m) (Line m))).left
        (Layers.Tape B T m s k)
      refine EF'.mount (k:=1+11+1) a ?_ ?_ ?_ ?_
      · intro H
        exact ((next ()).right (Bank.Layer B T m s)).map (out:=pages (B:=B) (m:=m) (n:=k+1))
          (f:=fun z' => Series.cons (Slots.view id H) z') (fun Z => .cons H Z) (fun _ => rfl)
      · exact AtLeast.weaken (Toll.finish (Toll.left
          (Toll.left (bank_price e S R h hc) _) _)) hb
      · unfold layerFee;omega
      unfold layerFee;omega) x

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def rollExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (MM.Product (Line m) T (Fin s)))
    (e : EC guarded.spec c 0) (S R : Reader B (Finset T)) (x : Book B m n)
    (hb : 0 < Fintype.card B) (hc : 2*fee (Line m)+fee T+64 ≤ c)
    (height : K → ℕ) (data : Storage (Layers.Tape B T m s n) K) :=
  (rollRaw e S R x hb hc).run height data

@[noinline, nospecialize] def rollJob (guarded : Guard (MM.Product (Line m) T (Fin s)))
    (e : EC guarded.spec c 0) (S R : Reader B (Finset T)) (x : Book B m n)
    (hb : 0 < Fintype.card B) (hc : 2*fee (Line m)+fee T+64 ≤ c) :
    EF' (Layers.roll guarded.spec S.view R.view (pages x)) pages (c+layerFee m B T) 1 :=
  { run := fun height data => rollExec guarded e S R x hb hc height data
    ok := (rollRaw e S R x hb hc).ok
    same := (rollRaw e S R x hb hc).same }

@[macro_inline] def roll {r : MM.Product (Line m) T (Fin s)}
    (e : EC r c 0) (S R : Reader B (Finset T)) (x : Book B m n)
    (hb : 0 < Fintype.card B) (hc : 2*fee (Line m)+fee T+64 ≤ c := by decide) :
    EF' (Layers.roll r S.view R.view (pages x)) pages (c+layerFee m B T) 1 :=
  Guard.call (P:=fun g : MM.Product (Line m) T (Fin s) =>
      EC g c 0 → EF' (Layers.roll g S.view R.view (pages x)) pages (c+layerFee m B T) 1)
    (fun g e => rollJob g e S R x hb hc)
    (r) e

end Rank2.Online.Batch
