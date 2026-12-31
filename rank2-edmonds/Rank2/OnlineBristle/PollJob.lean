import Rank2.OnlineBristle.Request

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space UniformForest UniformForest.Queue Internal Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

open Meso.Delay
variable {p t u z h : ℕ} [Fintype I]

@[macro_inline] def evaluate (g : Guard (Request A m p n a I))
    (k : ℕ) (v : Layout g.spec.Y) (d : OnlineDelay.Access g.spec.q c t)
    (r : EC g.spec.M c z) (s : EC g.spec.s.rows c h)
    (b : FF' g.spec.r (indices g.spec.Y) c (u*(m+1)))
    (f : Finish g.spec k c w)
    (hc : 2*limit m+8 ≤ c) (hh : h+4 ≤ c) :
    FF' (g.spec.run k) (Vote.view g.spec.Y) c (toll u t z w*(m+1)) := by
  refine (setup m ?_).mono le_rfl (toll_bound m u t z w)
  intro sz
  refine b.bind ?_
  intro R
  let a₀ := collectEC d v R k (by omega) sz
  refine appendFF (r.seq a₀) ?_
  refine formed (Y:=g.spec.Y) (r:=indices g.spec.Y R) (S:=Ballot.targets g.spec.Y k) sz ?_
  intro w₀ hw₀
  exact conclude (g:=g.spec) f
    ⟨_,OnlineShelf.shelves (indices g.spec.Y R) (Ballot.targets g.spec.Y k)
      (.snd (A:=A)) (.seq .fst g.spec.s.rows)⟩ w₀ hw₀
    (shelvesEC v R EC.snd sz (EC.fst.seq s) hc (by omega))

@[noinline,nospecialize] def pollRun (g : Guard (Request A m p n a I))
    (k : ℕ) (v : Layout g.spec.Y) (d : OnlineDelay.Access g.spec.q c t)
    (r : EC g.spec.M c z) (s : EC g.spec.s.rows c h)
    (b : FF' g.spec.r (indices g.spec.Y) c (u*(m+1)))
    (f : Finish g.spec k c w)
    (hc : 2*limit m+8 ≤ c) (hh : h+4 ≤ c)
    [Field K] [DecidableEq K] (g₀ : K → ℕ) (x : Storage A K) :=
  (evaluate g k v d r s b f hc hh).run g₀ x

@[noinline,nospecialize] def pollJob (g : Guard (Request A m p n a I))
    (k : ℕ) (v : Layout g.spec.Y) (d : OnlineDelay.Access g.spec.q c t)
    (r : EC g.spec.M c z) (s : EC g.spec.s.rows c h)
    (b : FF' g.spec.r (indices g.spec.Y) c (u*(m+1)))
    (f : Finish g.spec k c w)
    (hc : 2*limit m+8 ≤ c) (hh : h+4 ≤ c) :
    FF' (g.spec.run k) (Vote.view g.spec.Y) c (toll u t z w*(m+1)) where
  run g₀ x := pollRun g k v d r s b f hc hh g₀ x
  ok := (evaluate g k v d r s b f hc hh).ok
  same := (evaluate g k v d r s b f hc hh).same

end Rank2.OnlineBristle


