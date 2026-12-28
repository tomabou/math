import Tests.FourStars
import Tests.QuotaCost

/-!
# Every possible sequence of full tables on the four stars

The argument uses only the local laws of the implemented backend.
It does not prescribe which star the program must improve next.
-/

namespace GMP.FourStars

open Finset Instance UMP Outer
open scoped symmDiff

variable {T : Labels} {r c : ℕ} {C : ℝ} {p : Backend}

/-- The two edges of the last pair have private leaves. -/
theorem pad (h : G.Feasible T) : G.Feasible (insert 20 T) := by
  have leaf : ∀ (b : Bool) (f : Place),
      G.endsAt f (G.edge (20,b)).2 = if f = (20,b) then 1 else 0 := by decide
  intro S sub ne
  by_cases hit : ∃ e ∈ S, e.1 = 20
  · obtain ⟨⟨j,b⟩,he,last⟩ := hit
    change j = 20 at last
    subst j
    refine ⟨(G.edge (20,b)).2,?_⟩
    rw [degree,sum_congr rfl (fun f _ => leaf b f)]
    simp [he]
  refine h S ?_ ne
  intro e he
  refine mem_positions.mpr ?_
  exact (mem_insert.mp (mem_positions.mp (sub he))).resolve_left fun eq =>
    hit ⟨e,he,eq⟩

/-- Every change advancing at length five preserves the last pair. -/
theorem keeps_last (h : Lower G.matrix T 5) : 20 ∈ T := by
  by_contra out
  have good := pad ((G.feasible_iff_independent _).mpr h.feasible)
  have bound := h.length (insert 20 T) ⟨(G.feasible_iff_independent _).mp good,
    card_insert_of_notMem out⟩
  have eq := distance_overlap T (insert 20 T)
  rw [inter_eq_left.mpr (subset_insert _ _),card_insert_of_notMem out] at eq
  omega

theorem lower_five : Lower G.matrix (stage 0) 5 := by
  refine ⟨(G.feasible_iff_independent _).mp (feasible _),?_⟩
  intro I g
  exact (shortest 0).2.2.2.2 I ((G.feasible_iff_independent _).mpr g.1)
    (by rw [g.2]; exact Nat.lt_succ_self _)

abbrev Front (T : Labels) (r : ℕ) := Tight G.matrix (stage 0) T r 5

/-- The optimum differs from the initial selection precisely on the
twenty star labels. A tight improvement never needs to reverse a change
to reach that optimum. -/
theorem remaining (h : Front T r) : r ≤ 4 ∧ Tight G.matrix T (stage 4) (4-r) 5 := by
  have last := keeps_last (h.lower lower_five)
  have labels : ∀ j : Fin 21, j ∈ stage 0 ↔ j = 20 ∨ j ∉ stage 4 := by decide
  have tail : (20 : Fin 21) ∈ stage 4 := by decide
  have apart : (stage 0 ∆ T) ∩ (T ∆ stage 4) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j
    simp only [mem_inter,mem_symmDiff,labels]
    by_cases hj : j = 20
    · subst j
      simp [last,tail]
    tauto
  have eq := distance_triangle_exact (stage 0) T (stage 4)
  have bound := optimum.2 T ((G.feasible_iff_independent _).mpr h.feasible)
  have base := endpoints.2.2.1
  have top := endpoints.2.2.2.1
  have width : distance (stage 0) (stage 4) = 20 := endpoints.2.2.2.2
  have n := h.count
  rw [width,apart,card_empty,h.dist] at eq
  exact ⟨by omega,(G.feasible_iff_independent _).mp optimum.1,by omega,by omega⟩

#print axioms remaining

/-- Until the fourth gain, every table at length five fills its quota. -/
theorem gain5 (h : Capped.Laws p G c C) (i : Front T r) (small : r < 4) :
    ∃ U, Front U (r+1) ∧
      (p.table.run (Capped.params 31 5,board G T)).1 = (board G U,true) := by
  have low := i.lower lower_five
  have st : Short 31 2 := ⟨by decide,Nat.le_sqrt.mpr (by unfold Driver.dist; decide)⟩
  obtain ⟨o,law,res,_⟩ := h.table 2 T st low
  have full : o.entry.full = true := by
    cases flag : o.entry.full with
    | true => rfl
    | false =>
      have le := law.below flag
      rw [Quota.strict.2.2] at le
      have no : o.entry.wins = 0 := by omega
      have stay := law.move
      rw [no] at stay
      have rest := (remaining i).2
      rw [stay.zero] at rest
      have bound := law.residual flag (4-r) _ rest
      rw [no,zero_mul] at bound
      omega
  have mv := law.move
  rw [law.reached full,Quota.strict.2.2] at mv
  rw [full] at res
  exact ⟨_,(i.append mv lower_five).2,res⟩

/-- A lower bound strictly above the current length forces a miss both
in a table and in the subsequent fresh search. -/
theorem empty_at (h : Capped.Laws p G c C) {k : ℕ} (st : Short 31 k)
    (low : Lower G.matrix T (Driver.dist k + 1)) :
    (p.table.run (Capped.params 31 (Driver.dist k),board G T)).1 = (board G T,false) ∧
    (p.probe.run (Driver.dist k,board G T)).1 = (board G T,false) := by
  have base : Lower G.matrix T (Driver.dist k) :=
    ⟨low.feasible,fun U g => Nat.le_of_succ_le (low.length U g)⟩
  obtain ⟨o,law,res,_⟩ := h.table _ _ st base
  have bound := low.comparison law.move.feasible
  rw [law.move.count,Nat.add_sub_cancel_left,law.move.dist,Nat.mul_add,mul_one] at bound
  have no : o.entry.wins = 0 := by omega
  have stay := law.move
  rw [no] at stay
  have flag : o.entry.full = false := by
    cases f : o.entry.full with
    | false => rfl
    | true =>
      have yes := law.reached f
      have pos := Capped.cap_pos st.2
      omega
  obtain ⟨same,test,_⟩ := h.probe _ _ st base
  refine ⟨?_,Prod.ext same (Bool.eq_false_iff.mpr ?_)⟩
  · rw [res,← stay.zero,flag]
  intro hit
  obtain ⟨U,g,d⟩ := test.mp hit
  have longer := low.length U g
  omega

theorem first_misses (h : Capped.Laws p G c C) :
    (p.table.run (Capped.params 31 3,board G (stage 0))).1 = (board G (stage 0),false) ∧
    (p.probe.run (3,board G (stage 0))).1 = (board G (stage 0),false) := by
  have st : Short 31 1 := ⟨by decide,Nat.le_sqrt.mpr (by unfold Driver.dist; decide)⟩
  have four : Lower G.matrix (stage 0) 4 :=
    ⟨lower_five.feasible,fun U g => Nat.le_of_succ_le (lower_five.length U g)⟩
  exact empty_at h st four

theorem first_empty (h : Capped.Laws p G c C) :
    NearCapacity.Series (Capped.wrap p) (params 31 (Driver.dist 1))
      (board G (stage 0)) (board G (stage 0)) [] := by
  obtain ⟨miss,probe⟩ := first_misses h
  exact .done ((Capped.table_spec p 31 _ _ rfl).1.trans miss) probe

theorem maximal_lower (t : ℕ) : Lower G.matrix (stage 4) t := by
  refine ⟨(G.feasible_iff_independent _).mp optimum.1,?_⟩
  intro U g
  have le := optimum.2 U ((G.feasible_iff_independent _).mpr g.1)
  rw [g.2] at le
  omega

theorem stop (h : Capped.Laws p G c C) :
    (p.next.run (board G (stage 4))).1 = (board G (stage 4),true) := by
  obtain ⟨r,ok,ans,_⟩ := h.next _ (maximal_lower _)
  cases r with
  | none => exact ans
  | some U =>
    have sz := optimum.2 U ((G.feasible_iff_independent _).mpr ok.1.1)
    rw [ok.1.2] at sz
    omega

#print axioms gain5
#print axioms first_empty
#print axioms stop

/-- Input and output of each backend call, in the order of the
fixed-record computation. A full table returns true. The two probes
report no hit, while the terminal flag says to stop. -/
structure CallPath (p : Backend) (I J K : Labels) : Prop where
  one : Front I 1
  two : Front J 2
  three : Front K 3
  seed : (Greedy.routine.run (GMP.encode G)).1 = board G (stage 0)
  short : (p.table.run (Capped.params 31 3,board G (stage 0))).1 = (board G (stage 0),false)
  probe3 : (p.probe.run (3,board G (stage 0))).1 = (board G (stage 0),false)
  first : (p.table.run (Capped.params 31 5,board G (stage 0))).1 = (board G I,true)
  second : (p.table.run (Capped.params 31 5,board G I)).1 = (board G J,true)
  third : (p.table.run (Capped.params 31 5,board G J)).1 = (board G K,true)
  fourth : (p.table.run (Capped.params 31 5,board G K)).1 = (board G (stage 4),true)
  last : (p.table.run (Capped.params 31 5,board G (stage 4))).1 = (board G (stage 4),false)
  probe5 : (p.probe.run (5,board G (stage 4))).1 = (board G (stage 4),false)
  terminal : (p.next.run (board G (stage 4))).1 = (board G (stage 4),true)

/-- Complete reduced execution. The three intermediate boards are
taken from the actual loop, irrespective of tie breaking. -/
def FullRun (p : Backend) : Prop :=
  ∃ I J K : Labels, CallPath p I J K ∧
    reduceRun (Capped.wrap p) (GMP.encode G) =
      (GMP.mask (stage 4),QuotaCost.fee p (GMP.encode G)
        (board G (stage 0)) (board G I) (board G J) (board G K) (board G (stage 4)))

theorem exact_run (h : Capped.Laws p G c C) : FullRun p := by
  have st : Short 31 2 := ⟨by decide,Nat.le_sqrt.mpr (by unfold Driver.dist; decide)⟩
  have begin : (Greedy.routine.run (GMP.encode G)).1 = board G (stage 0) := by
    rw [(Greedy.routine_spec G).1,board,← (Greedy.run_spec G).1]
    have inp : GMP.encode G = (31,data) := Endpoints.roundtrip _
    have g := (congrArg (fun x => (Greedy.run x).1 = GMP.mask (stage 0)) inp).mpr forward_mask
    rw [g]
  have start : Front (stage 0) 0 := Tight.refl lower_five.feasible 5
  obtain ⟨I,i,a⟩ := gain5 h start (by decide)
  obtain ⟨J,j,b⟩ := gain5 h i (by decide)
  obtain ⟨K,k,d⟩ := gain5 h j (by decide)
  obtain ⟨U,u,e⟩ := gain5 h k (by decide)
  have eq : U = stage 4 := (remaining u).2.zero
  subst U
  obtain ⟨last,probe⟩ := empty_at h st (maximal_lower _)
  obtain ⟨short,probe3⟩ := first_misses h
  have done := stop h
  exact ⟨I,J,K,⟨i,j,k,begin,short,probe3,a,b,d,e,last,probe,done⟩,
    QuotaCost.bill p _ _ _ _ _ _ begin rfl rfl rfl rfl rfl
      (first_empty h) a b d e last probe done⟩

open GMP.Panels

/-- The calls use the synchronized search and the actual table wrapper. -/
def Installed (p : Backend) := ∃ a, p = Shelf.backend a Search.U1.methods

/-- One implementation with the unrestricted guarantee realizes all
six table calls on this instance, including the strict cap. -/
theorem full_run :
    ∃ p : Backend, GMP.Solves (Capped.solver p) ∧ Installed p ∧ FullRun p := by
  obtain ⟨p,_,_,pos,ok⟩ := Shelf.assemble Records.short_program Press.two_name_program
    Third.three_name_program Sunrise.plain_program Sunrise.packed_program
  have h := Shelf.implementation Search.U1.nonneg pos Search.U1.correct ok
  exact ⟨_,Capped.solves h,⟨p,rfl⟩,exact_run (h.2 31 21 (by decide) (by decide)
    (by decide) (by decide) G)⟩

#print axioms full_run
end GMP.FourStars

