import FastLDMI.Audit.HalfAudit.Heap

/-! # Which keys are observed while building the tournament -/

open Finset
open LDMI hiding join
namespace FastLDMI.HalfAudit
open Gliding.Tourney
open MM (Result)
variable {V : Type} {G : V → V → Prop} {x y : Heap V} {g g' : V → V → Result ℤ}
  {t t' : V × V → Result Bool} {r : V × V}


def ValidRows (G : V → V → Prop) (w : List (V × List V)) :=
  ∀ z ∈ w, ∀ i ∈ z.2, G i z.1

theorem ValidRows.seed_ok {w : List (V × List V)} (p : ValidRows G w) :
    Enclosed G (seed w) := by
  cases w with
  | nil => trivial
  | cons z w =>
    rcases z with ⟨j,s⟩
    exact p (j,s) (by simp)

theorem agree_build (e : Agree G g' g) (k n : ℕ) {w : List (V × List V)}
    (p : ValidRows G w) :
    build g' k n w = build g k n w ∧ Enclosed G (build g k n w).value := by
  induction k generalizing n w with
  | zero => exact ⟨rfl,trivial⟩
  | succ k ih =>
    obtain ⟨cut,_⟩ := DTree.Match.cutAt_ok (n/2) w
    simp only [build,cut]
    split
    · exact ⟨rfl,p.seed_ok⟩
    have u : ValidRows G (w.take (n/2)) := fun z t => p z (List.mem_of_mem_take t)
    have v : ValidRows G (w.drop (n/2)) := fun z t => p z (List.mem_of_mem_drop t)
    obtain ⟨hu,a⟩ := ih (n/2) u
    obtain ⟨hv,b⟩ := ih (n-n/2) v
    obtain ⟨hj,c⟩ := agree_join e a b
    exact ⟨by simp only [hu,hv,hj],c⟩

theorem agree_prepare [DecidableEq V] (e : Agree G g' g) {q : V → ℤ} {s z : List V}
    (a : Asc q s) (b : Asc (-q) z)
    (p : ∀ i ∈ s, ∀ j ∈ z, 0 ≤ q i + q j → G i j) :
    prepare q g' s z = prepare q g s z ∧ Enclosed G (prepare q g s z).value := by
  have ok : ValidRows G (sweep q s z).value := by
    rw [(sweep_ok a b).1]
    intro u h i k
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    obtain ⟨hi,y⟩ := List.mem_filter.mp k
    exact p i hi j hj (of_decide_eq_true y)
  let n := (Blocking.Emit.Seq.count z).value
  obtain ⟨r,d⟩ := agree_build e (n+1) n ok
  dsimp only [n] at r
  exact ⟨by simp only [prepare,r],d⟩

variable [DecidableEq V] [Fintype V] {F L : Finset V} {p p' : V → Result Bool}

/-- Includes the sorted stream construction, suffix sweep, all recursive
splits, choices of child minima and their comparisons. -/
theorem agree_plant (d : Axis V) (q : V → ℤ)
    (u : Chooses p F) (v : Chooses p' L)
    (e : Agree (fun i j => (i,j) ∈ grid q F L) g' g) :
    plant d p p' q g' = plant d p p' q g ∧
      Enclosed (fun i j => (i,j) ∈ grid q F L) (plant d p p' q g).value := by
  obtain ⟨h,_,a,_⟩ := stream_ok d u q
  obtain ⟨k,_,b,_⟩ := stream_ok d v (-q)
  obtain ⟨r,o⟩ := agree_prepare e a b (fun i hi j hj z =>
    inGrid.mpr ⟨(h i).mp hi,(k j).mp hj,z⟩)
  let w := Gliding.Spool.fill d fun i => ⟨-q i,Arms.Dag.steps [.read,.read,.read,.read,.mul,.write]⟩
  exact ⟨congrArg
    (fun j : Result (Heap V) => (⟨j.value,(stream d p q).cost+w.cost+
      (stream d p' (-q)).cost+j.cost+40⟩ : Result (Heap V))) r,o⟩

end FastLDMI.HalfAudit
