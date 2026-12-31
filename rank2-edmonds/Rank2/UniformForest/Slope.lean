import Rank2.UniformForest.Teach

/-! Route by comparing two rows at individual vertices. Only a table
of binary ancestors and the current root are needed as control data. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}


abbrev Row (f : Bank A Unit (Line m)) (c b : ℕ) :=
  ∀ i : Line m, EC (f () i) c b

@[macro_inline] def quotient (x : Row f c b) (y : Row g c w)
    (hc : b+w+8 ≤ c) (r : Fin m) : EC (Lead.quotient f g r) c 0 :=
  EC.cond ((y (r,0)).isZero (by omega))
    (fun _ => (x (r,1)).divide (y (r,1)) (by omega))
    (fun _ => (x (r,0)).divide (y (r,0)) (by omega)) (by omega)

@[macro_inline] def compare (x : Row f c b) (y : Row g c w)
    (hc : b+w+8 ≤ c) (r i : Fin m) : EC (Lead.compare f g r i) c 0 :=
  EC.cond (((x (i,0)).sub ((quotient x y hc r).mul (y (i,0))
      (by omega)) (by omega)).isZero (by omega))
    (fun _ => ((x (i,1)).sub ((quotient x y hc r).mul (y (i,1))
      (by omega)) (by omega)).isZero (by omega))
    (fun _ => EC.flag false (by omega)) (by omega)

namespace Walk

def jump (a : Navigation.Lifts m) (k : ℕ) (i : Fin m) :=
  if h : k < a.size then (a.files.get ⟨k,h⟩).get i else i

theorem jump_eq (a : Navigation.Lifts m) (k : ℕ) (i : Fin m) :
    jump a k i = Forest.Road.atLevel a.read k i := by
  have h := a.exact
  unfold jump Forest.Road.atLevel
  split <;> split <;> first | rfl | omega

@[macro_inline] def dive (a : Navigation.Lifts m)
    (x : Row f c b) (y : Row g c w) (hc : b+w+8 ≤ c)
    (r : Fin m) (hr : r=T.root) (n : ℕ) :
    ∀ i, FF (Forest.Road.dive (J:=Fin p) a.read T f g n i) c 2 := by
  refine Online.descend (P:=fun n => ∀ i, FF (Forest.Road.dive (J:=Fin p) a.read T f g n i) c 2)
    (fun _ i => ?_) (fun k ih i => ?_) n
  · rw [Forest.Road.dive,← jump_eq]
    exact FF'.label (view:=id) (Lead.line (jump a 0 i) i)
  · rw [Forest.Road.dive,← jump_eq,← hr]
    exact (FF'.branch (compare x y hc r (jump a k i)) (fun _ => ih () i)
      (fun _ => ih () (jump a k i)) (by omega)).pad


@[macro_inline] def trace (a : Navigation.Lifts m)
    (x : Row f c b) (y : Row g c w) (hc : b+w+8 ≤ c)
    (r : Fin m) (hr : r=T.root) (n : ℕ) (G : Guide m (Fin p)) (l : List (Fin m)) :
    FF (Forest.Road.trace a.read T f g n G l) c 2 := by
  refine Online.descendList (P:=fun l => FF (Forest.Road.trace a.read T f g n G l) c 2)
    (fun _ => ?_) (fun i _ ih => ?_) l
  · rw [Forest.Road.trace]
    exact FF'.label (view:=id) G
  · rw [Forest.Road.trace,← hr]
    exact (FF'.branch (compare x y hc r i) ih
      (fun _ => dive a x y hc r hr n i) (by omega)).pad

@[macro_inline] def route (a : Navigation.Lifts m)
    (x : Row f c b) (y : Row g c w) (hc : b+w+8 ≤ c)
    (r : Fin m) (hr : r=T.root) (L : Lead m (Fin p)) :
    FF (Forest.Road.route a.read T f g (levels m) L) c 0 := by
  rw [← a.exact,Forest.Road.route,← hr]
  exact FF'.branch (compare x y hc r r)
    (fun _ => trace a x y hc r hr a.size L.accept L.sites)
    (fun _ => FF'.label (view:=id) (Lead.line r r)) (by omega)

end Walk
end Queue
end Rank2.UniformForest
