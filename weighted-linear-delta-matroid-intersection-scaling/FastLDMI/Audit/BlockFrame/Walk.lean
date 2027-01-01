import FastLDMI.Audit.BlockFrame.Primitive

/-! A single scan of a stored list. The callback is an internal template parameter, instantiated by the fixed procedures in Tables. Read the current element before recursion and commit it on return. -/

namespace FastLDMI.Audit.BlockFrame
open LDMI DTree Arbor Tier
open scoped Matrix
noncomputable section

variable {T I U V W K A : Type}

structure Pass (V K U A : Type) where
  out : Run V K (U → A)
  visits : List U
  writes : List U

variable [DecidableEq U] (init : A) (f : U → Run V K A)

def walk : List U → Pass V K U A
  | [] => ⟨⟨fun _ => init,[.tag,.branch,.literal,.jump]⟩,[],[]⟩
  | i :: l =>
    let x := f i
    let r := walk l
    ⟨⟨Function.update r.out.value i x.value,
      [.tag,.branch,.load,.load,.jump] ++ x.trace ++ [.jump] ++ r.out.trace ++ [.store]⟩,
      i::r.visits,r.writes ++ [i]⟩

theorem walk_order (l : List U) :
    (walk init f l).visits = l ∧ (walk init f l).writes = l.reverse := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih => simp only [walk,ih.1,ih.2,List.reverse_cons,and_self]

theorem walk_result (l : List U) :
    (walk init f l).out.result = Blocking.Emit.fillLoop (fun i => (f i).result) init l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [walk,Blocking.Emit.fillLoop,← ih]
    simp only [Run.result,List.length_append,List.length_cons,List.length_nil]

theorem walk_accesses (l : List U) :
    (walk init f l).out.accesses = l.flatMap (fun i => (f i).accesses) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [walk,List.flatMap_cons,← ih]
    simp only [Run.accesses,List.filterMap_append,List.filterMap_cons,Step.address,
      List.filterMap_nil,List.nil_append,List.append_nil]

theorem walk_cost {n : ℕ} (u : ∀ i, (f i).trace.length = n) (l : List U) :
    (walk init f l).out.trace.length = 4+(7+n)*l.length := by
  induction l with
  | nil => simp only [walk,List.length_nil,List.length_cons,mul_zero,add_zero]
  | cons i l ih =>
    rw [walk]
    simp only [List.length_append,List.length_cons,List.length_nil,u,ih,mul_add,mul_one]
    omega

def scan (a : Index U) : Pass V K U A :=
  let x := walk init f a.list
  ⟨⟨x.out.value,[.load,.load,.allocate,.jump] ++ x.out.trace⟩,x.visits,x.writes⟩

theorem scan_result (a : Index U) :
    (scan init f a).out.result = a.fill init (fun i => (f i).result) := by
  rw [Index.fill,← walk_result]
  simp only [scan,Run.result,List.length_append,List.length_cons,List.length_nil]

theorem scan_cost {n : ℕ} (u : ∀ i, (f i).trace.length = n) (a : Index U) :
    (scan init f a).out.trace.length = 8+(7+n)*a.len := by
  simp only [scan,List.length_append,List.length_cons,List.length_nil,
    walk_cost init f u,Index.len]
  omega

theorem scan_accesses (a : Index U) :
    (scan init f a).out.accesses = a.list.flatMap (fun i => (f i).accesses) := by
  rw [← walk_accesses init f]
  unfold scan Run.accesses
  rw [List.filterMap_append]
  rfl

theorem scan_order (a : Index U) :
    (scan init f a).visits = a.list ∧ (scan init f a).writes = a.list.reverse :=
  walk_order init f a.list

theorem full (a : Index U) :
    (scan init f a).writes.Nodup ∧ ∀ i, i ∈ (scan init f a).writes := by
  rw [(scan_order init f a).2]
  exact ⟨List.nodup_reverse.mpr a.nodup,fun i => List.mem_reverse.mpr (a.contains i)⟩

end
end FastLDMI.Audit.BlockFrame
