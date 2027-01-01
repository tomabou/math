import FastLDMI.Arms.TJ.Queue.Prime

/-!
Scalar expansion of the activity mask in TJ.Queue. Each key receives
one bit write. Testing the direct entry first saves a full row scan on
each artificial source. The exact number of remaining row scans is the
number of physical columns, independently of their order.
-/
open Finset LDMI
namespace FastLDMI.Audit.Flash
open Arms Arms.Dag Arms.TJ Arms.TJ.Lane
variable {U V I A K : Type} [LinearOrder U] [Field K] [DecidableEq K]

def row (C : Board U K) (i : U) : List U → Measured Bool
  | [] => ⟨false,0⟩
  | j :: l =>
    let r := row C i l
    ⟨decide (C.2 i j ≠ 0) || r.result,steps [
      .read,.jump,.read,.read,.jump,.read,.jump,.jump,.write,.write] + r.time⟩

omit [LinearOrder U] in
theorem row_exact (C : Board U K) (i : U) (l : List U) :
    row C i l = ⟨l.any fun j => decide (C.2 i j ≠ 0),l.length*10⟩ := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [row,ih,Nat.add_mul,Nat.add_comm,steps]

def flag (C : Board U K) (l : List U) (i : U) : Measured Bool :=
  if C.1 i ≠ 0 then ⟨true,0⟩ else row C i l

def write (s : Finset U) (i : U) (b : Bool) := if b then insert i s else s.erase i

def fill (C : Board U K) (l : List U) : List U → Measured (Finset U)
  | [] => ⟨∅,steps [.read,.read,.write,.read,.jump,.write,.write]⟩
  | i :: t =>
    let s := fill C l t
    let r := flag C l i
    ⟨write s.result i r.result,s.time+steps [
      .read,.jump,.read,.read,.jump,.read,.write,.write,.write,.write]+r.time⟩

theorem fill_result (C : Board U K) (l t : List U) (x : U) :
    x ∈ (fill C l t).result ↔ x ∈ t ∧
      (C.1 x ≠ 0 ∨ ∃ j ∈ l, C.2 x j ≠ 0) := by
  induction t with
  | nil => simp [fill]
  | cons i t ih =>
    by_cases h : x = i
    · subst x
      by_cases a : C.1 i ≠ 0 <;> simp [fill,write,flag,a,row_exact]
      split <;> simp_all
    · simp only [fill,write,List.mem_cons,h,false_or]
      split <;> simp [h,ih]

theorem fill_time (C : Board U K) (l t : List U) (v : t.Nodup) :
    (fill C l t).time = 7 + t.length*10 +
      (t.toFinset.filter fun i => C.1 i = 0).card*l.length*10 := by
  induction t with
  | nil => simp [fill,steps]
  | cons i t ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp v
    have z : i ∉ t.toFinset.filter fun j => C.1 j = 0 :=
      fun k => a (List.mem_toFinset.mp (mem_filter.mp k).1)
    by_cases h : C.1 i = 0
    · simp only [fill,ih b,flag,if_neg (not_not.mpr h),row_exact,List.length_cons,
        List.toFinset_cons,filter_insert,if_pos h,card_insert_of_notMem z,
        steps,List.length_nil,List.length_cons]
      ring
    simp only [fill,ih b,flag,if_pos h,List.length_cons,List.toFinset_cons,
      filter_insert,if_neg h,steps,List.length_nil,List.length_cons]
    ring

variable [LinearOrder I] [LinearOrder A] [Fintype I] [Fintype A]

theorem physical (π : A → V) (J : V → Board I K) (H : I → I → K) :
    (univ.filter fun x => (Queue.feed π J H).1 x = 0).card = Fintype.card I := by
  let e : I ↪ Idx A I := ⟨pos,fun _ _ h => pos_eq.mp h⟩
  have k : (univ.filter fun x => (Queue.feed π J H).1 x = 0) = univ.map e := by
    ext x
    induction x using Lane.cases with
    | u a => simp [Queue.feed,sheet,mem_map,e]
    | v i => simp [Queue.feed,sheet,e]
  rw [k,card_map,card_univ]

theorem flash_exact (o : Order (Idx A I)) (π : A → V) (J : V → Board I K)
    (H : I → I → K) :
    fill (Queue.feed π J H) o.axis.indices o.axis.indices = Queue.flash o π J H := by
  have e : (fill (Queue.feed π J H) o.axis.indices o.axis.indices).result =
      (Queue.flash o π J H).result := by
    ext i
    simp [fill_result,Queue.flash,o.axis.contains]
  have t : (fill (Queue.feed π J H) o.axis.indices o.axis.indices).time =
      (Queue.flash o π J H).time := by
    rw [fill_time _ _ _ o.axis.nodup,o.axis.complete,physical]
    rfl
  exact congrArg₂ Measured.mk e t

end FastLDMI.Audit.Flash
