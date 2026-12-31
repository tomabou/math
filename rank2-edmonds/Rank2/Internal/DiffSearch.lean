import Rank2.Internal.Digits
import Rank2.Internal.SomeTriple

/-! A labelled triangle search uses two filtered relations per digit. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.BoolMM
open Code Run Cut Frag

variable {m n w h W H : ℕ} {K : Type} [Field K] [DecidableEq K] {A : Wire} {x : A K}
    {g : Gauge K} {E F G : Relation m} {q : Product m} {T U : Test m} {a b : Lab m n}

def tagged (E F G : Relation m) (a b : Lab m n) : Tagged m n K := (input E F G,a,b)

def atDigit (o : Fin m) (q : Product m) (s : Digit n) : Code (Tagged m n) (Result m) :=
  let A : Code (Tagged m n) (Three m) := .fst
  let C : Code (Tagged m n) (Both (Labels m n) (Labels m n)) := .snd
  let u := Code.pair ((A.seq .fst).seq .fst) (C.seq .fst)
  let v := Code.pair ((A.seq .fst).seq .snd) (C.seq .snd)
  let r := (u.seq (filtered m s)).pair (v.seq (filtered m (other s)))
  .seq (.pair r (A.seq .snd)) (find o q)

def oneW (m n w : ℕ) := filterW m n + filterW m n + (w + chooseW m)

theorem digitTest (hq : Valid q w) (g : Gauge K) (o : Fin m)
    (E F G : Relation m) (a b : Lab m n) (s : Digit n) :
    Yields g (atDigit o q s) (tagged E F G a b) (Found (matchAt E F G a b s))
      (oneW m n w) 0 := by
  have hx := Peek.fst (A := Three m) (B := Both (Labels m n) (Labels m n))
    g (input E F G) (a,b)
  have hy := Peek.snd (A := Three m) (B := Both (Labels m n) (Labels m n))
    g (input E F G) (a,b)
  have he := hx.left.left.cost (small g E)
  have hf := hx.left.right.cost (small g F)
  have hg := hx.right.cost (small g G)
  have ha := hy.left.cost (h := 0) (fun _ _ => trivial)
  have hb := hy.right.cost (h := 0) (fun _ _ => trivial)
  have hu := (he.pair ha).seq (filtered_ok g s a E)
  have hv := (hf.pair hb).seq (filtered_ok g (other s) b F)
  exact (Yields.seq ((hu.pair hv).pair hg) (find_ok hq g o _ _ G)).weaken
    (by unfold oneW; omega) le_rfl

def search (o : Fin m) (q : Product m) : Code (Tagged m n) (Result m) :=
  multiple o (atDigit o q)

def searchW (m n w : ℕ) := multipleW (digits n * 2) (oneW m n w)

theorem search_ok (hq : Valid q w) (g : Gauge K) (o : Fin m)
    (E F G : Relation m) (a b : Lab m n) :
    Yields g (search o q) (tagged E F G a b) (Found (different E F G a b)) (searchW m n w) 0 := by
  have hx := multiple_ok (U := different E F G a b) o (digitTest hq g o E F G a b)
    (fun i t j => diff_iff i t j)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hx
  exact hx

end Rank2.Internal.BoolMM
