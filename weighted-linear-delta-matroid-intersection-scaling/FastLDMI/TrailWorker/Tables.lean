import FastLDMI.TrailWorker.Scan
import FastLDMI.TrailWorker.Collect

/-! The finite selector fixes the table computation. All cases write each position explicitly. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def ratioPair (ψ : I → I) (x y : Reply I K) (i : I) : Evaluation (Bool × K) := do
  let j ← load i
  let b ← member y.free j
  let a ← entry x.ratio j
  let k ← entry ψ j
  let c ← entry y.ratio k
  let d ← times a c
  let m ← save b
  let r ← save d
  pure (m,r)

theorem pair_eq (ψ : I → I) (x y : Reply I K) (i : I) :
    measure (ratioPair ψ x y i) = Pay.product ψ x y i := rfl

inductive Mode (I K : Type) where
  | fixed (A J : Finset I) (ψ : I → I) (U : Finset I)
  | moving (C : Dag.Board I K) (A J : Finset I) (ψ : I → I) (U : Finset I)
      (k : I) (p : Option I) (b : Bool)
  | merged (ψ : I → I) (x y : Reply I K)

def perform (h : ZeroOracle z) : Mode I K → I → Evaluation (Bool × K)
  | .fixed A J ψ U,i => idle A J ψ U i
  | .moving C A J ψ U k p b,i => advance h C A J ψ U k p b i
  | .merged ψ x y,i => ratioPair ψ x y i

def original : Mode I K → I → Measured (Bool × K)
  | .fixed A J ψ U,i => Pay.idle A J ψ U i
  | .moving C A J ψ U k p b,i => Pay.advance (symbols C) A J ψ U k p b i
  | .merged ψ x y,i => Pay.product ψ x y i

theorem perform_eq (h : ZeroOracle z) (m : Mode I K) (i : I) :
    measure (perform h m i) = original m i := by
  cases m with
  | fixed => exact idle_exact ..
  | moving => exact advance_exact h ..
  | merged => exact pair_eq ..

abbrev Tables (I K : Type) := Finset I × (I → K)

def putBit (s : Finset I) (i : I) (b : Bool) : Evaluation (Finset I) :=
  ⟨if b then insert i s else s.erase i,[.store]⟩

def putRatio (r : I → K) (i : I) (x : K) : Evaluation (I → K) :=
  ⟨Function.update r i x,[.store]⟩

def write (i : I) (v : Bool × K) (old : Tables I K) : Evaluation (Tables I K) := do
  let b ← load v.1
  let x ← load v.2
  let s ← putBit old.1 i b
  let t ← putRatio old.2 i x
  let r ← save s
  let q ← save t
  pure (r,q)

def stamp (h : ZeroOracle z) (m : Mode I K) (old : Tables I K) :
    List I → Evaluation (Tables I K)
  | [] => ⟨old,dispatch.events ++ [.allocate,.allocate]⟩
  | i::l =>
    let a := load i
    let s := load l
    let t := stamp h m old s.value
    let q := perform h m a.value
    let y := write a.value q.value t.value
    ⟨y.value,dispatch.events ++ a.events ++ s.events ++ jump.events ++ t.events ++
      jump.events ++ q.events ++ y.events⟩
termination_by structural l => l

theorem stamp_eq (h : ZeroOracle z) (m : Mode I K) (l : List I) :
    measure (stamp h m (∅,0) l) = Pay.stamp (original m) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [stamp,Pay.stamp,← perform_eq h,← ih]
    apply measure_eq
    refine ⟨rfl,?_⟩
    dsimp only
    rw [List.length_append,List.length_append,List.length_append,List.length_append]
    change 5 + (stamp h m (∅,0) l).events.length + 1 + (perform h m i).events.length + 6 =
      (stamp h m (∅,0) l).events.length + (perform h m i).events.length + 12
    omega

end
end FastLDMI.TrailWorker

/-! Both allocated arrays are completely overwritten. Their unspecified initial contents cannot affect observations. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}

theorem covers (a : Axis I) (i : I) : i ∈ a.indices := by
  induction a with
  | fin => simp [Axis.indices]
  | sum a b p q =>
    rw [Axis.indices]
    cases i with
    | inl j => exact List.mem_append_left _ (List.mem_map_of_mem (p j))
    | inr j => exact List.mem_append_right _ (List.mem_map_of_mem (q j))

variable [LinearOrder I] [Field K] {z : K → Bool}

theorem stamp_events (h : ZeroOracle z) (m : Mode I K) (u v : Tables I K) (l : List I) :
    (stamp h m u l).events = (stamp h m v l).events := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [stamp,stamp]
    dsimp only [TrailSteps.load]
    rw [ih]
    rfl

theorem stamped (h : ZeroOracle z) (m : Mode I K) (u : Tables I K)
    (l : List I) (i : I) (e : i ∈ l) :
    let t := (stamp h m u l).value
    let q := (perform h m i).value
    (i ∈ t.1 ↔ q.1 = true) ∧ t.2 i = q.2 := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    let t := (stamp h m u l).value
    let q := (perform h m j).value
    rw [stamp]
    change (i ∈ (if q.1 then insert j t.1 else t.1.erase j) ↔ _) ∧
      Function.update t.2 j q.2 i = _
    by_cases b : i = j
    · subst i
      change (j ∈ (if q.1 then insert j t.1 else t.1.erase j) ↔ q.1 = true) ∧
        Function.update t.2 j q.2 j = q.2
      cases q.1 <;> simp
    · have d := ih ((List.mem_cons.mp e).resolve_left b)
      split <;> simpa only [Finset.mem_insert,Finset.mem_erase,b,ne_eq,not_false_eq_true,
        true_and,false_or,Function.update_of_ne b] using d

theorem independent (h : ZeroOracle z) (m : Mode I K) (u v : Tables I K) (a : Axis I) :
    stamp h m u a.indices = stamp h m v a.indices := by
  have p : (stamp h m u a.indices).value = (stamp h m v a.indices).value := by
    apply Prod.ext
    · apply Finset.ext
      intro i
      exact (stamped h m u _ i (covers a i)).1.trans (stamped h m v _ i (covers a i)).1.symm
    · exact funext fun i =>
        (stamped h m u _ i (covers a i)).2.trans (stamped h m v _ i (covers a i)).2.symm
  change (⟨(stamp h m u a.indices).value,(stamp h m u a.indices).events⟩ : Evaluation _) = _
  rw [p,stamp_events h m u v]

end
end FastLDMI.TrailWorker

/-! The table writer stores the three references of the reply. The single-root path uses a one-bit stack. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def table (h : ZeroOracle z) (o : Order I) (m : Mode I K) (l : List (Dag.Label I K)) :
    Evaluation (Reply I K) := do
  let t ← stamp h m (∅,0) o.axis.indices
  let bits ← load l
  let mask ← load t.1
  let values ← load t.2
  let a ← save bits
  let b ← save mask
  let c ← save values
  pure ⟨a,b,c⟩

theorem table_eq (h : ZeroOracle z) (o : Order I) (m : Mode I K) (l : List (Dag.Label I K)) :
    measure (table h o m l) = Pay.table o (original m) l := by
  rw [Pay.table,← stamp_eq h]
  apply measure_eq
  refine ⟨rfl,?_⟩
  rw [table,bind_events,List.length_append]
  rfl

def solo (h : ZeroOracle z) (o : Order I) (A J : Finset I) (ψ : I → I) (U : Finset I)
    (i : I) (P : Script I K) (tag : I × I) : Evaluation (Reply I K) := do
  let j ← load i
  let b ← member U j
  let s ← push b []
  jump
  let t ← collect P tag s
  jump
  let q ← table h o (.fixed A J ψ U) t
  let a ← load q
  jump
  pure a

theorem solo_eq (h : ZeroOracle z) (o : Order I) (A J : Finset I) (ψ : I → I) (U : Finset I)
    (i : I) (P : Script I K) (tag : I × I) :
    measure (solo h o A J ψ U i P tag) = Pay.solo o A J ψ U i P tag := by
  have d : original (K:=K) (.fixed A J ψ U) = Pay.idle A J ψ U := rfl
  rw [Pay.solo,← collect_eq,← d,← table_eq h]
  apply measure_eq
  refine ⟨rfl,?_⟩
  simp only [solo,bind_events,bind_value,List.length_append,TrailSteps.measure,TrailSteps.load,
    jump,pure_events,pure_value,push,save,member,List.length_cons,List.length_nil]
  change _ = _ + 8
  omega

end
end FastLDMI.TrailWorker
