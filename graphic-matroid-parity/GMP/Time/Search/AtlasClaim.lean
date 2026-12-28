import GMP.Time.Search.AtlasSplit
import GMP.Time.Search.StartRank

/-!
# Ten possible predecessor updates at a split
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Parcel

abbrev Entry := ℕ × ℕ

def amend (f : Directory) (u : Entry) : Directory :=
  fun e => if u.1 ≤ e ∧ (f e).1 ≤ u.1 then u else f e

def enter (s : Store) (n : ℕ) (v : Group) (x : ℕ) : Option Entry :=
  let r := interval s (part v (x/2)) (x%2)
  if r.1 < r.2 then some (r.1,n+x/2) else none

def claims (s : Store) (n : ℕ) (v : Group) (t : ℕ) :=
  (List.range t).filterMap (enter s n v)

def filled (f : Directory) (s : Store) (n : ℕ) (v : Group) :=
  (claims s n v 10).foldl amend f

theorem claims_step (s : Store) (n : ℕ) (v : Group) (t : ℕ) :
    claims s n v (t+1) = claims s n v t ++ (enter s n v t).toList := by
  simp only [claims,List.range_succ,List.filterMap_append]
  cases q : enter s n v t <;> simp [q]

theorem mem_claims {n : ℕ} {v : Group} {u : Entry} :
    u ∈ claims s n v 10 ↔ ∃ a < 5, u.2 = n+a ∧ Mark s (part v a) u.1 := by
  simp only [claims,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨x,h,r⟩
    simp only [enter] at r
    split at r
    · rename_i w
      have eq := Option.some.inj r
      subst u
      exact ⟨x/2,by omega,rfl,x%2,by omega,rfl,w⟩
    contradiction
  rintro ⟨a,h,q,t,d,m,y⟩
  refine ⟨2*a+t,by omega,?_⟩
  have v₁ : (2*a+t)/2 = a := by omega
  have v₂ : (2*a+t)%2 = t := by omega
  simp only [enter,v₁,v₂,ite_eq_left (m ▸ y : (interval s (part v a) t).1 <
    (interval s (part v a) t).2)]
  exact congrArg some (Prod.ext m.symm q.symm)

variable {f : Directory} {u : Entry} {l : List Entry}

def Dominant (u : Entry) (e : ℕ) (l : List Entry) :=
  ∀ a ∈ l, a.1 ≤ e → u.1 ≤ a.1 → a = u

theorem stable (q : f e = u) (d : Dominant u e l) : l.foldl amend f e = u := by
  induction l generalizing f with
  | nil => exact q
  | cons b l ih =>
    apply ih _ (fun _ h => d _ (List.mem_cons_of_mem _ h))
    unfold amend
    rw [q]
    split
    · rename_i g
      exact d b List.mem_cons_self g.1 g.2
    rfl

theorem wins (z : u.1 ≤ e) (q : (f e).1 ≤ u.1) (d : Dominant u e l)
    (w : u ∈ l) : l.foldl amend f e = u := by
  induction l generalizing f with
  | nil => contradiction
  | cons b l ih =>
    have sub : Dominant u e l := fun _ h => d _ (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp w with rfl|m
    · apply stable _ sub
      exact ite_eq_left ⟨z,q⟩
    apply ih _ sub m
    unfold amend
    split
    · rename_i g
      by_contra! r
      exact r.ne (congrArg Prod.fst (d _ List.mem_cons_self g.1 r.le)).symm
    exact q

end GMP.Search.Atlas

