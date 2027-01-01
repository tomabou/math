import FastLDMI.Emission.Selection

/-! Three closed bit programs. A scan evaluates the current cell before the recursive call, then writes once on return. Lists of addresses are observations of this order. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq T] [DecidableEq I]

inductive Kernel (T I : Type) (m : ℕ) : Type → Type where
  | pair (x : Root.Ends T) : Kernel T I m T
  | root (c : Column T I m) (x : Root.Ends T) (D : Finset (Axes T I)) :
      Kernel T I m (Fin m)
  | maximum (c : Column T I m) (s : Finset T) (D : Finset (Axes T I)) :
      Kernel T I m (Fin m)

def eval : {V : Type} → Kernel T I m V → V → Evaluation Bool
  | _,.pair x,i => select x i
  | _,.root c x D,i => rootBit c x D i
  | _,.maximum c s D,i => maxBit c s D i

structure Draw (V : Type) where
  cells : V → Bool
  events : List Steps.Event
  reads : List V
  writes : List V

def countDraw (p : Draw V) := MM.Result.mk p.cells p.events.length

variable [DecidableEq V]

def loop (p : Kernel T I m V) : List V → Draw V
  | [] => ⟨fun _ => false,[.tag,.branch,.literal,.jump],[],[]⟩
  | i :: l =>
    let x := eval p i
    let r := loop p l
    ⟨Function.update r.cells i x.value,
      [.tag,.branch,.load,.load,.jump] ++ x.events ++ [.jump] ++ r.events ++ [.store],
      i::r.reads,r.writes ++ [i]⟩

theorem loop_order (p : Kernel T I m V) (l : List V) :
    (loop p l).reads = l ∧ (loop p l).writes = l.reverse := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih => simp only [loop,ih.1,ih.2,List.reverse_cons,and_self]

theorem loop_eq (p : Kernel T I m V) (l : List V) :
    countDraw (loop p l) =
      Blocking.Emit.fillLoop (fun i => counted (eval p i)) false l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [loop,Blocking.Emit.fillLoop,← ih]
    simp only [countDraw,counted,List.length_append,List.length_cons,List.length_nil]

def scan (d : Index V) (p : Kernel T I m V) : Draw V :=
  let x := loop p d.list
  ⟨x.cells,[.load,.load,.allocate,.jump] ++ x.events,x.reads,x.writes⟩

theorem scan_order (d : Index V) (p : Kernel T I m V) :
    (scan d p).reads = d.list ∧ (scan d p).writes = d.list.reverse :=
  loop_order p d.list

theorem written (d : Index V) (p : Kernel T I m V) :
    (scan d p).writes.Nodup ∧ ∀ i, i ∈ (scan d p).writes := by
  rw [(scan_order d p).2]
  exact ⟨List.nodup_reverse.mpr d.nodup,fun i => List.mem_reverse.mpr (d.contains i)⟩

theorem scan_eq (d : Index V) (p : Kernel T I m V) :
    countDraw (scan d p) = d.fill false (fun i => counted (eval p i)) := by
  rw [Index.fill,← loop_eq]
  simp only [scan,countDraw,List.length_append,List.length_cons,List.length_nil]

end
end FastLDMI.Emission

/-! The ordinal index is computed by the same sequence of successor passes as Index.numbers. Its setup time includes all earlier rows. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}

def bump : List (Fin m) → Evaluation (List (Fin (m+1)))
  | [] => ⟨[],[.tag,.branch,.literal]⟩
  | i::l =>
    let y := i.succ
    let r := bump l
    ⟨y::r.value,[.tag,.branch,.load,.load,.jump,.load,.arithmetic,.store,.jump] ++
      r.events ++ [.allocate,.store,.store]⟩

theorem bump_eq (l : List (Fin m)) :
    counted (bump l) = Blocking.Emit.Seq.maps (fun i => MM.Result.mk i.succ 3) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [bump,Blocking.Emit.Seq.maps,← ih]
    simp only [counted,List.length_append,List.length_cons,List.length_nil]

def range : (n : ℕ) → Evaluation (List (Fin n))
  | 0 => ⟨[],[.compare,.branch,.literal]⟩
  | n+1 =>
    let x := range n
    let y := bump x.value
    ⟨0::y.value,[.compare,.branch,.arithmetic,.jump] ++ x.events ++ [.jump] ++
      y.events ++ [.literal,.allocate,.store,.store,.jump]⟩

theorem range_eq (n : ℕ) : counted (range n) = Index.ranging n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [range,Index.ranging,← ih]
    change _ = MM.Result.mk (0::(Blocking.Emit.Seq.maps
      (fun i : Fin n => MM.Result.mk i.succ 3) (range n).value).value)
      ((range n).events.length+(Blocking.Emit.Seq.maps
        (fun i : Fin n => MM.Result.mk i.succ 3) (range n).value).cost+10)
    rw [← bump_eq]
    simp only [counted,List.length_append,List.length_cons,List.length_nil]
    congr 1
    omega

theorem range_val (n : ℕ) : (range n).value = List.finRange n :=
  (congrArg MM.Result.value (range_eq n)).trans (Index.ranging_spec n).1

def numbers (n : ℕ) : Evaluation (Index (Fin n)) :=
  let r := range n
  have h := range_val n
  ⟨⟨r.value,by change (range n).value.Nodup; rw [h]; exact List.nodup_finRange _,
      by change ∀ i, i ∈ (range n).value; rw [h]; exact List.mem_finRange⟩,
    r.events ++ [.load,.store,.jump]⟩

theorem numbers_eq (n : ℕ) : counted (numbers n) = Index.numbers n := by
  have a : (range n).value = (Index.ranging n).value :=
    congrArg MM.Result.value (range_eq n)
  have b : (range n).events.length = (Index.ranging n).cost :=
    congrArg MM.Result.cost (range_eq n)
  apply MM.Result.mk.injEq _ _ _ _ |>.mpr
  constructor
  · apply Index.mk.injEq _ _ _ _ _ _ |>.mpr
    exact a
  change ((range n).events ++ _).length = (Index.ranging n).cost + 3
  rw [List.length_append,b]
  rfl

end
end FastLDMI.Emission
