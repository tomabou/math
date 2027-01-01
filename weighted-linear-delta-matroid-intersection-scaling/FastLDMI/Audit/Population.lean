import FastLDMI.HI.Code.Run

/-!
The population stored beside each HI mask is maintained during writes.
A dense scan counts true bits along a nodup axis. A list of marks may
repeat keys, so the sparse update first tests the old bit. Neither use
of the population requires a cardinality pass.
-/
open LDMI Finset
namespace FastLDMI.Audit.Population
open HI.Code

variable {U : Type} [DecidableEq U]

structure Tally (U : Type) where
  bits : U → Bool
  pop : ℕ
  time : ℕ

def dense (p : U → Prop) [DecidablePred p] (t : U → ℕ) : List U → Tally U
  | [] => ⟨fun _ => false,0,1+4⟩
  | i::l =>
    let y := dense p t l
    let b := decide (p i)
    ⟨Function.update y.bits i b,if b then y.pop + 1 else y.pop,y.time + t i + 2 + 4⟩

def Stored (s : Finset U) (t : ℕ) (r : Tally U) :=
  (∀ i, r.bits i = true ↔ i ∈ s) ∧ r.pop = s.card ∧ r.time = t

theorem dense_exact (p : U → Prop) [DecidablePred p] (t : U → ℕ) (l : List U)
    (h : l.Nodup) :
    Stored (l.toFinset.filter p) (1+visit l (fun i => t i+2)) (dense p t l) := by
  induction l with
  | nil => simp [dense,Stored,visit]
  | cons i l ih =>
    obtain ⟨a,w⟩ := List.nodup_cons.mp h
    obtain ⟨u,e,g⟩ := ih w
    refine ⟨?_,?_,?_⟩
    · intro j
      by_cases b : j = i
      · subst j; simp [dense]
      simp [dense,b,u]
    · have z : i ∉ l.toFinset.filter p := fun m => a (List.mem_toFinset.mp (mem_filter.mp m).1)
      by_cases b : p i <;> simp [dense,b,filter_insert,card_insert_of_notMem z,e]
    simp only [dense,visit,List.map_cons,List.sum_cons] at g ⊢
    omega

theorem mask_stored [Fintype U] (d : Axis U) (p : U → Prop) [DecidablePred p] (t : U → ℕ) :
    Stored (univ.filter p) (1+visit d.indices (fun i => t i+2)) (dense p t d.indices) := by
  simpa only [d.complete] using dense_exact p t d.indices d.nodup

def clear : List U → Tally U
  | [] => ⟨fun _ => false,0,2+4⟩
  | i::l =>
    let y := clear l
    ⟨Function.update y.bits i false,y.pop,y.time+1+4⟩

theorem clear_exact (l : List U) :
    clear l = ⟨fun _ => false,0,2+visit (List.range l.length) (fun _ => 1)⟩ := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    simp only [clear,ih,visit,List.map_const',List.length_range,List.sum_replicate,
      smul_eq_mul,List.length_cons]
    congr 1
    · funext j; by_cases e : j = i <;> simp [e]
    omega

def marked (d : Axis U) : List U → Tally U
  | [] =>
    let y := clear d.indices
    ⟨y.bits,y.pop,y.time+4⟩
  | i::l =>
    let y := marked d l
    let old := y.bits i
    ⟨Function.update y.bits i true,if old then y.pop else y.pop+1,y.time+4+4⟩

theorem marked_exact (d : Axis U) (l : List U) :
    Stored l.toFinset (markTime d.len l) (marked d l) := by
  induction l with
  | nil => simp [marked,Stored,clear_exact,markTime,Axis.len,visit]
  | cons i l ih =>
    obtain ⟨u,e,g⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro j
      by_cases b : j = i
      · subst j; simp [marked]
      simp [marked,b,u]
    · by_cases b : i ∈ l.toFinset
      · simp only [marked,(u i).mpr b,if_true,e,List.toFinset_cons,insert_eq_of_mem b]
      simp only [marked,if_neg (mt (u i).mp b),e,List.toFinset_cons,card_insert_of_notMem b]
    simp only [marked,markTime,visit,List.map_cons,List.sum_cons] at g ⊢
    omega

end FastLDMI.Audit.Population
