import Tests.QuotaTally

/-!
# Nine visits to the synchronous loop on the four stars

A complete pass visits both scans on every requested day, including days on
which neither scan produces any records. We retain the cost of the actual
Grow and Join calls, the assignment and branch in `round`, and each test
and increment in `untilFrom`.
-/

namespace GMP.FourStars

open GMP.Outer GMP.Search GMP.Search.Ordered GMP.Search.Ordered.Input
open GMP.Search.Schedule GMP.Panels UMP UMP.HI

namespace Calendar

variable {Q X Y : Type} (E : Rounds Q X Y ℕ) (d : Dims)

/-- A chronological derivation of a run in which every Grow and Join
    returns a miss. The last index is the complete result and cost. -/
inductive Pass : ℕ → ℕ → Q → HitMark ℕ → Cost.Run (Marked Q ℕ) → Prop where
  | stop (i q t) : Pass i 0 q t ((q,t),1)
  | step {i k q t g u z}
      (grow : E.grow ((i,d),q) = g) (first : g.1.2.2.1 = false)
      (join : E.join (g.1.1,g.1.2.1) = u) (second : u.1.2.1 = false)
      (tail : Pass (i+1) k u.1.1 u.1.2 z) :
      Pass i (k+1) q t (z.1,g.2+u.2+5+z.2)

def part (i k : ℕ) (q : Q) (t : HitMark ℕ) : Cost.Run (Marked Q ℕ) :=
  let z := Cost.untilFrom (fun j s => E.body (j,s)) k i (d,q,t)
  (z.1.2,z.2)

theorem all_days {i k : ℕ} {q : Q} {t : HitMark ℕ}
    (h : (part E d i k q t).1.2.1 = false) :
    Pass E d i k q t (part E d i k q t) := by
  induction k generalizing i q t with
  | zero => exact .stop i q t
  | succ k ih =>
    have cold : (E.round ((i,d),q)).1.2.1 = false := by
      cases hits : (E.round ((i,d),q)).1.2.1 with
      | false => rfl
      | true => simpa only [part,Cost.untilFrom,Rounds.body,hits,ite_true] using h
    have grow : (E.grow ((i,d),q)).1.2.2.1 = false := by
      cases hits : (E.grow ((i,d),q)).1.2.2.1 with
      | false => rfl
      | true => simpa only [Rounds.round,Cost.bind,Rounds.finish,Cost.branch,
          Cost.ret,hits,ite_true] using cold
    let g := E.grow ((i,d),q)
    let u := E.join (g.1.1,g.1.2.1)
    have eq : E.round ((i,d),q) = (u.1,g.2+u.2+2) := by
      simp only [Rounds.round,Cost.bind,Rounds.finish,Cost.branch,Cost.ret,grow,
        Bool.false_eq_true,ite_false,Nat.zero_add,g,u,Prod.mk.injEq,true_and]
      omega
    rw [eq] at cold
    change u.1.2.1 = false at cold
    have next : part E d i (k+1) q t =
        ((part E d (i+1) k u.1.1 u.1.2).1,g.2+u.2+5+(part E d (i+1) k u.1.1 u.1.2).2) := by
      simp only [part,Cost.untilFrom,Rounds.body,cold,Bool.false_eq_true,ite_false,eq]
    rw [next] at h ⊢
    exact .step rfl grow rfl cold (ih h)

variable {Z : Type} (P : Plant Z X Y) {n m C : ℕ}
  {H : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {k : ℕ}

def entry (H : Instance (Fin n) (Fin m)) (s : UMP.Selection m) :=
  (P.init (board H s)).1

def visit (H : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ) :=
  P.visits.run (k,dimensions H.matrix s,entry P H s)

def Complete (H : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ) :=
  (visit P H s k).1.2.1 = false ∧
  Pass P.visits (dimensions H.matrix s) 0 k (entry P H s) P.visits.lower.miss (visit P H s k)

theorem full (all : P.Working C H) (size : Compact n m)
    (low : Lower H.matrix s (Driver.dist k)) : Complete P H s k := by
  obtain ⟨_,funded⟩ := all s low.feasible
  obtain ⟨_,done,_⟩ := GMP.Search.freeze low
  have flag := (funded.missed size done).tag
  rw [done] at flag
  change (P.record (k,k,board H s)).1.2.2.1 = false at flag
  rw [P.record_eq,(P.checkpoint_spec H s k).1] at flag
  have miss : (visit P H s k).1.2.1 = false := flag
  exact ⟨miss,all_days _ _ miss⟩


/-- The caps are chosen by the outer driver. These limits are the
    separate arguments supplied by the six tables, two probes and `next`. -/
def itinerary (I J K : Labels) : List (ℕ × Labels) :=
  [(1,stage 0),(2,stage 0),(2,stage 0),(2,I),(2,J),(2,K),(2,stage 4),
   (3,stage 4),(31/2,stage 4)]

theorem count (I J K : Labels) :
    (itinerary I J K).length = 9 ∧ ((itinerary I J K).map Prod.fst).sum = 31 :=
  ⟨rfl,rfl⟩

def installed := Service.plant Desk.localLibrary (Forge.routine Desk.localLibrary)

theorem size : Schedule.Compact 31 21 :=
  ⟨by decide,by decide,by decide,by decide⟩

theorem ready : installed.Working (Amort.coefficient+1500000) G :=
  fun _ hs => ⟨_,Service.funded (Forge.works Amort.priced) size hs⟩

theorem bounds {p : Backend} {I J K : Labels} (path : CallPath p I J K) :
    ∀ z ∈ itinerary I J K, Lower G.matrix z.2 (Driver.dist z.1) := by
  have first : Lower G.matrix (stage 0) (Driver.dist 1) :=
    ⟨lower_five.feasible,fun x h => (by decide : Driver.dist 1 ≤ 5).trans (lower_five.length x h)⟩
  simp only [itinerary,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true]
  exact ⟨first,lower_five,lower_five,path.one.lower lower_five,path.two.lower lower_five,
    path.three.lower lower_five,maximal_lower _,maximal_lower _,maximal_lower _⟩

end Calendar

open Calendar

theorem CallPath.rounds {p : Backend} {I J K : Labels} (path : CallPath p I J K)
    (uses : Installed p) :
    (∃ a, p = Shelf.backend a installed.methods) ∧
    (itinerary I J K).length = 9 ∧ ((itinerary I J K).map Prod.fst).sum = 31 ∧
    ∀ z ∈ itinerary I J K, Complete installed G z.2 z.1 := by
  exact ⟨uses,(count I J K).1,(count I J K).2,fun z hz => full _ ready size (bounds path z hz)⟩

#print axioms CallPath.rounds

end GMP.FourStars
