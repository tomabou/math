import GMP.Time.Search.Harvest
import GMP.Time.Search.Entrances

/-!
# Reading the two entrance names

A length of zero selects the supplied fallback. Both stack reads use
the first occurrence of the common block recorded by the climbing loop.
-/

namespace GMP.Search.Climb

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input

def entrance (x : ℕ × ℕ × Stack) : Run ℕ :=
  branch (Cost.eq x.1 0)
    (fun _ => ret x.2.1)
    (fun _ => Cost.bind (Cost.sub x.1 1) fun j =>
      Cost.read x.2.2 j 0)

theorem entrance_checked : Expr Bit entrance := by certify_cost

theorem entrance_cost (k u : ℕ) (a : Stack) : (entrance (k,u,a)).2 ≤ 5 := by
  by_cases e : k = 0 <;>
    simp [entrance,Cost.eq,Cost.sub,Cost.read,Cost.bind,branch,ret,e]

variable {n m k : ℕ} {p : List (Node n m)} {a : Track} {t : State (Node n m) Bit}
  {f : Fork (Node n m)} {g : Node n m} {q : Guide} {r : Found}

theorem entrance_spec (len : k = p.length)
    (stack : ∀ i < p.length, p[i]?.map num = some (a.entry i)) (u : ℕ) :
    (entrance (k,u,a.stack)).1 = (p.getLast?.map num).getD u := by
  subst k
  by_cases empty : p.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp empty
    rfl
  rw [List.getLast?_eq_getElem?,stack _ (show p.length-1 < p.length by omega)]
  simp [entrance,Cost.eq,Cost.sub,Cost.read,Cost.bind,branch,Track.entry,empty]

theorem Found.Matches.first (d : r.Matches q t f) (e : Entrances t f)
    (high : f.high.head? = some g) :
    (entrance (r.highSize,0,r.work.high.stack)).1 = num g := by
  rw [entrance_spec d.highLen d.highStack,e.high,high]
  rfl

theorem Found.Matches.second (d : r.Matches q t f) (e : Entrances t f) (g : Node n m) :
    (entrance (r.lowSize,num g,r.work.low.stack)).1 = num (f.low.head?.getD g) := by
  rw [entrance_spec d.lowLen d.lowStack,e.low]
  cases f.low.head? <;> rfl

end GMP.Search.Climb
