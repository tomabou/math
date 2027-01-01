import FastLDMI.Audit.Closures.Sweep

/-!
Only the addresses `p i` for supplied `i` will be read. Clear those cells
**before** marking. Colors need not be in the current page, and duplicate
addresses are harmless. The scratch array starts with arbitrary contents.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
open Finset LDMI Micro Arms.Dag Control FastLDMI.Steps
noncomputable section
variable {I A : Type} [LinearOrder I] {H U V : Finset I} {l : List I}
  {u v : I → Bool} {x y : Mask I} {a b : Tag I} {k : I}


variable (p : I → I) (old : I → Bool)

def reset : List I → Evaluation (I → Bool)
  | [] => ⟨old,[.branch]⟩
  | i::t =>
    let r := reset t
    ⟨Function.update r.value (p i) false,
      [.branch,.load,.load] ++ r.events ++ [.fetch,.store,.jump]⟩

theorem reset_cell (i : I) (h : i ∈ l) : (reset p old l).value (p i) = false := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    simp only [reset]
    by_cases b : p i = p j
    · rw [b,Function.update_self]
    rw [Function.update_of_ne b]
    exact ih ((List.mem_cons.mp h).resolve_left (mt (congrArg p) b))

theorem reset_time (l : List I) : (reset p old l).events.length = 1+l.length*6 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [reset,List.length_append,List.length_cons,List.length_nil,ih]
    omega

/-- `earlier (some k) q` tests the tag of `q`, takes its value when
available and compares one pair of indices. The two paths are distinguished. -/
def least (i : I) : Option I → Evaluation (Option I)
  | none => ⟨some i,[.tag,.branch,.store]⟩
  | some j => ⟨if i ≤ j then some i else some j,[.tag,.branch,.load,.compare,.branch,.store]⟩

theorem least_ok (i : I) (q : Option I) :
    (least i q).value = earlier (some i) q ∧ (least i q).events.length ≤ 6 := by
  cases q with
  | none => exact ⟨rfl,show 3 ≤ 6 by decide⟩
  | some j =>
    simp only [least,earlier,min_def]
    split <;> exact ⟨rfl,by decide⟩

def mark (u : I → Bool) : List I → Evaluation (Mask I)
  | [] => ⟨⟨old,none⟩,[.branch,.literal,.store]⟩
  | j::t =>
    let r := mark u t
    if u j then
      let k := p j
      let s := least k r.value.low
      ⟨⟨Function.update r.value.bits k true,s.value⟩,
        [.branch,.load,.load] ++ r.events ++ [.fetch,.branch,.fetch,.store,.load] ++
          s.events ++ [.jump]⟩
    else ⟨r.value,[.branch,.load,.load] ++ r.events ++ [.fetch,.branch,.jump]⟩

theorem mark_ok (e : ∀ i ∈ l, u i = true ↔ i ∈ U) :
    let a := mark p old u l
    let b := stamp p U l
    (∀ i, a.value.bits i = true ↔ i ∈ b.1 ∨ old i = true) ∧
      a.value.low = b.2 ∧ a.events.length ≤ 3+l.length*15 := by
  induction l with
  | nil => simp [mark,stamp]
  | cons j l ih =>
    obtain ⟨w,z,t⟩ := ih fun i h => e i (List.mem_cons_of_mem j h)
    have q := e j (List.mem_cons_self ..)
    by_cases b : u j = true
    · obtain ⟨m,c⟩ := least_ok (p j) (mark p old u l).value.low
      simp only [mark,stamp,if_pos b,if_pos (q.mp b),List.length_append,
        List.length_cons,List.length_nil]
      refine ⟨?_,m.trans (by rw [z]),by omega⟩
      intro i
      by_cases h : i = p j
      · subst i
        simp
      rw [Function.update_of_ne h,mem_insert,or_iff_right h]
      exact w i
    simp only [mark,stamp,if_neg b,if_neg (mt q.mpr b),List.length_append,
      List.length_cons,List.length_nil]
    exact ⟨w,z,by omega⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
