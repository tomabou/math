import Rank2.UniformForest.Choose
import Rank2.UniformForest.Connect

/-! Recover a genuine two-column witness by ordered, short-circuiting
search. Including the cost of building the constant-size arithmetic
formula still gives a constant multiple of the original trace cost. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}

open Circuit

variable {q : Circuit.Reader A (Key m (Channel p) Unit)}

@[macro_inline] def charge {B : Wire} {p : Code A B} (e : EC p c b) (r : ℕ) :
    EC p c (b+r) where
  run h y := tick (r*16384) (e.run h y)
  ok := by
    intro K _ _ N h y x hx
    have ht := e.ok h hx
    refine ⟨ht.rep,ht.peak,?_⟩
    unfold Credit
    rw [← Nat.add_assoc,Nat.add_mul]
    exact (Nat.add_comm _ _).le.trans
      (Nat.add_le_add ht.paid (Nat.mul_le_mul_left _ (rate_large _)))
  same := by
    intro K _ _ h g y
    exact ⟨(e.same h g y).1,congrArg (r*16384+·) (e.same h g y).2⟩

namespace Reader

@[macro_inline] def trial (r : Reader q c b) (s : StripTest m p) (u v : Channel p) :
    EC (s.test q u v) c 8 :=
  charge (nonzero (r.sum (outward u v s.i s.j s.mode)) (by have := r.room;omega)) 8

@[macro_inline] def select (r : Reader q c b) (s : StripTest m p) (hc : 24 ≤ c) :
    FF (s.select q) c 8 := by
  unfold StripTest.select
  refine (Search.orderedChoose (fun i => r.trial s (.inl i) s.d) hc).bind (b':=5) ?_
  intro i
  refine (Search.orderedChoose (fun j => r.trial s (.inl i) (.inl j)) hc).bind (b':=2) ?_
  intro j
  exact FF'.label (view:=id) (i,j)

end Reader
end Rank2.UniformForest
