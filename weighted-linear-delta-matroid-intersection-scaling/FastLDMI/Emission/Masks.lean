import FastLDMI.Emission.Scan

/-! Produce dense mask arrays. Support is an extensional interpretation of the returned bytes. The worker itself returns arrays. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq T] [DecidableEq I]

def rootTrace (b n z : List Steps.Event) : List Steps.Event :=
  [.load,.load,.load,.load,.jump] ++ b ++ [.jump,.store,.load,.jump] ++ n ++
    [.jump,.load,.load,.load,.jump] ++ z ++ [.jump,.load,.allocate,.store,.store,.jump]

def maximumTrace (n z : List Steps.Event) : List Steps.Event :=
  [.load,.jump] ++ n ++ [.jump,.load,.load,.load,.load,.jump] ++ z ++ [.jump,.store,.jump]

theorem rootTrace_cost (b n z : List Steps.Event) :
    (rootTrace b n z).length = b.length+n.length+z.length+20 := by
  simp only [rootTrace,List.length_append,List.length_cons,List.length_nil]
  omega

theorem maximumTrace_cost (n z : List Steps.Event) :
    (maximumTrace n z).length = n.length+z.length+11 := by
  simp only [maximumTrace,List.length_append,List.length_cons,List.length_nil]
  omega

def root (a : Axis T) (c : Column T I m) (x : Root.Ends T)
    (D : Finset (Axes T I)) : Evaluation ((T → Bool) × (Fin m → Bool)) :=
  let b := scan (Index.ofAxis a) (Kernel.pair (I:=I) (m:=m) x)
  let n := numbers m
  let z := scan n.value (.root c x D)
  ⟨(b.cells,z.cells),rootTrace b.events n.events z.events⟩

def maximum (c : Column T I m) (t : Finset T) (D : Finset (Axes T I)) :
    Evaluation (Fin m → Bool) :=
  let n := numbers m
  let z := scan n.value (.maximum c t D)
  ⟨z.cells,maximumTrace n.events z.events⟩

def viewRoot [Fintype T] (x : Evaluation ((T → Bool) × (Fin m → Bool))) :
    MM.Result (Finset T × Finset (Fin m)) :=
  ⟨(Blocking.Emit.bits x.value.1,Blocking.Emit.bits x.value.2),x.events.length⟩

def viewMaximum (x : Evaluation (Fin m → Bool)) : MM.Result (Finset (Fin m)) :=
  ⟨Blocking.Emit.bits x.value,x.events.length⟩

theorem root_summary [Fintype T] (a : Axis T) (c : Column T I m) (x : Root.Ends T)
    (D : Finset (Axes T I)) :
    viewRoot (root a c x D) =
      let b := countDraw (scan (Index.ofAxis a) (Kernel.pair (I:=I) (m:=m) x))
      let n := counted (numbers m)
      let z := countDraw (scan n.value (.root c x D))
      MM.Result.mk (Blocking.Emit.bits b.value,Blocking.Emit.bits z.value)
        (b.cost+n.cost+z.cost+20) := by
  simp only [root,viewRoot,countDraw,counted,rootTrace_cost]

theorem maximum_summary (c : Column T I m) (t : Finset T)
    (D : Finset (Axes T I)) :
    viewMaximum (maximum c t D) =
      let n := counted (numbers m)
      let z := countDraw (scan n.value (.maximum c t D))
      MM.Result.mk (Blocking.Emit.bits z.value) (n.cost+z.cost+11) := by
  simp only [maximum,viewMaximum,countDraw,counted,maximumTrace_cost]

theorem root_eq [Fintype T] (a : Axis T) (σ : Axes T I ≃ Fin m) (x : Root.Ends T)
    (D : Finset (Axes T I)) :
    viewRoot (root a σ.symm x D) = Root.emit a σ x D := by
  simp only [root_summary,scan_eq,numbers_eq,eval,select_exact,rootBit_exact]
  rfl

theorem maximum_eq (σ : Axes T I ≃ Fin m) (t : Finset T) (D : Finset (Axes T I)) :
    viewMaximum (maximum σ.symm t D) = Maximum.emit σ t D := by
  simp only [maximum_summary,scan_eq,numbers_eq,eval,maxBit_exact]
  rfl

end
end FastLDMI.Emission

/-! Exact clocks of both emitters, including the successive construction of the full ordinal index. Neither clock depends on mask contents. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq T] [DecidableEq I]

theorem bump_time (l : List (Fin m)) :
    (bump l).events.length = 3 + 12*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [bump,List.length_append,List.length_cons,List.length_nil,ih]
    omega

theorem range_time (n : ℕ) : (range n).events.length = 6*n^2 + 7*n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [range,List.length_append,List.length_cons,List.length_nil,
      bump_time,range_val,List.length_finRange,ih]
    ring

theorem numbers_time (n : ℕ) : (numbers n).events.length = 6*n^2 + 7*n + 6 := by
  simp only [numbers,List.length_append,List.length_cons,List.length_nil,range_time]

theorem numbers_len (n : ℕ) : (numbers n).value.len = n := by
  rw [Index.length,Fintype.card_fin]

def weight : {V : Type} → Kernel T I m V → ℕ
  | _,.pair _ => 12
  | _,.root _ _ _ => 27
  | _,.maximum _ _ _ => 27

theorem cell_time (p : Kernel T I m V) (i : V) :
    (eval p i).events.length = weight p := by
  cases p with
  | pair => rfl
  | root c x D =>
    change (counted (rootBit c x D i)).cost = 27
    simp only [rootBit,finish_exact,lookup,Evaluation.either]
    cases c i <;> rfl
  | maximum c s D =>
    change (counted (maxBit c s D i)).cost = 27
    simp only [maxBit,finish_exact,lookup,Evaluation.either]
    cases c i <;> rfl

theorem loop_time [DecidableEq V] (p : Kernel T I m V) (l : List V) :
    (loop p l).events.length = 4 + (7+weight p)*l.length := by
  induction l with
  | nil => simp only [loop,List.length_nil,List.length_cons,Nat.mul_zero,Nat.add_zero]
  | cons i l ih =>
    simp only [loop,List.length_append,List.length_cons,List.length_nil,cell_time,ih]
    ring

theorem scan_time [DecidableEq V] (d : Index V) (p : Kernel T I m V) :
    (scan d p).events.length = 8 + (7+weight p)*d.len := by
  simp only [scan,List.length_append,List.length_cons,List.length_nil,loop_time,Index.len]
  omega

theorem root_time (a : Axis T) (c : Column T I m) (x : Root.Ends T)
    (D : Finset (Axes T I)) :
    (root a c x D).events.length = 6*m^2 + 41*m + 19*a.len + 42 := by
  have e : (Index.ofAxis a).len = a.len := rfl
  simp only [root,rootTrace_cost,scan_time,weight,numbers_time,numbers_len,e]
  ring

theorem maximum_time (c : Column T I m) (t : Finset T) (D : Finset (Axes T I)) :
    (maximum c t D).events.length = 6*m^2 + 41*m + 25 := by
  simp only [maximum,maximumTrace_cost,scan_time,weight,numbers_time,numbers_len]
  ring

end
end FastLDMI.Emission
