import FastLDMI.Audit.TrimRows.Step

/-! There are two statically chosen destinations. A scalar scan writes entries of a row and an outer scan publishes completed row handles. The full address sequence records the order of both kinds of writes. -/

namespace FastLDMI.Audit.TrimRows
open LDMI Blocking MM
open scoped Matrix
noncomputable section

variable {T I K A : Type}

variable [DecidableEq T] [DecidableEq I] (d : Target T I) (init : A)
    (f : Axes T I → Run T I A)

def walk : List (Axes T I) → Run T I (Axes T I → A)
  | [] => ⟨fun _ => init,[.tag,.branch false,.empty,.jump]⟩
  | i :: l =>
    let x := f i
    let r := walk l
    ⟨Function.update r.value i x.value,
      [.tag,.branch true,.load,.load,.jump] ++ x.trace ++ [.jump] ++ r.trace ++
        [.access (d.destination i)]⟩

theorem walk_result (l : List (Axes T I)) :
    (walk d init f l).result = Emit.fillLoop (fun i => (f i).result) init l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [walk,Emit.fillLoop,← ih]
    simp only [Run.result,List.length_append,List.length_cons,List.length_nil]

theorem walk_order (l : List (Axes T I)) :
    (walk d init f l).addresses =
      l.flatMap (fun i => (f i).addresses) ++ l.reverse.map d.destination := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold Run.addresses at ih
    simp only [walk,Run.addresses,List.filterMap_append,List.filterMap_cons,Step.atCell,
      List.filterMap_nil,List.nil_append,List.flatMap_cons,List.reverse_cons,
      List.map_append,List.map_cons,List.map_nil,ih,List.append_assoc]

theorem walk_cost {n : ℕ} (u : ∀ i, (f i).trace.length = n) (l : List (Axes T I)) :
    (walk d init f l).trace.length = 4+(7+n)*l.length := by
  induction l with
  | nil => simp only [walk,List.length_nil,List.length_cons,mul_zero,add_zero]
  | cons i l ih =>
    rw [walk]
    simp only [List.length_append,List.length_cons,List.length_nil,u,ih,mul_add,mul_one]
    omega

def scan (a : Axis (Axes T I)) : Run T I (Axes T I → A) :=
  let x := walk d init f a.indices
  ⟨x.value,[.load,.load,.allocate,.jump] ++ x.trace⟩

theorem scan_result (a : Axis (Axes T I)) :
    (scan d init f a).result = Emit.fill a init (fun i => (f i).result) := by
  rw [Emit.fill,← walk_result d]
  simp only [scan,Run.result,List.length_append,List.length_cons,List.length_nil]

theorem scan_cost {n : ℕ} (u : ∀ i, (f i).trace.length = n) (a : Axis (Axes T I)) :
    (scan d init f a).trace.length = 8+(7+n)*a.len := by
  simp only [scan,List.length_append,List.length_cons,List.length_nil,
    walk_cost d init f u,Axis.len]
  omega

theorem scan_order (a : Axis (Axes T I)) :
    (scan d init f a).addresses =
      a.indices.flatMap (fun i => (f i).addresses) ++ a.indices.reverse.map d.destination := by
  rw [← walk_order d init f]
  unfold scan Run.addresses
  rw [List.filterMap_append]
  rfl

end
end FastLDMI.Audit.TrimRows
