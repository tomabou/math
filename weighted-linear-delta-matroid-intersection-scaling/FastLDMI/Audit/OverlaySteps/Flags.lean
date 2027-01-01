import FastLDMI.Audit.OverlaySteps.Loops

/-! A dense mask and its population, both written on the same pass. -/
namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI Finset

structure Bits (U : Type) where
  slots : U → Bool
  count : ℕ

variable {U : Type} [DecidableEq U]

def record (p : U → Log Bool) (stale : U → Bool) : List U → Log (Bits U)
  | [] => ⟨⟨stale,0⟩,[.alloc,.openLoop,.literal,.test,.closeLoop]⟩
  | i::is =>
    let a := record p stale is
    let t := p i
    let c := a.value.count + if t.value then 1 else 0
    ⟨⟨Function.update a.value.slots i t.value,c⟩,
     a.tape ++ [.index] ++ t.tape ++ [.branch,.add,.write,.advance,.test]⟩

theorem record_slot (p : U → Log Bool) (stale : U → Bool) (l : List U) (i : U) :
    (record p stale l).value.slots i = if i ∈ l then (p i).value else stale i := by
  induction l with
  | nil => simp [record]
  | cons j l ih =>
    by_cases h : i = j
    · subst j; simp [record]
    simp [record,ih,h]

theorem record_count (p : U → Log Bool) (stale : U → Bool) (l : List U) (hl : l.Nodup) :
    (record p stale l).value.count =
       (l.toFinset.filter (fun i => (p i).value = true)).card := by
  induction l with
  | nil => simp [record]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp hl
    have m : i ∉ l.toFinset.filter (fun j => (p j).value = true) := by simp [a]
    cases e : (p i).value <;> simp [record,ih b,filter_insert,e,card_insert_of_notMem m]

theorem record_time (p : U → Log Bool) (stale : U → Bool) (l : List U) :
    (record p stale l).time = 1+visit l (fun i => (p i).time+2) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [Log.time,record,visit,List.length_append,List.length_nil,List.length_cons,
      List.map_cons,List.sum_cons] at *
    omega

theorem record_exact [Fintype U] (d : Axis U) (p : U → Log Bool)
    {S : Finset U} (ok : ∀ i, (p i).value = true ↔ i ∈ S) (stale : U → Bool) :
    (∀ i, (record p stale d.indices).value.slots i = true ↔ i ∈ S) ∧
    (record p stale d.indices).value.count = S.card ∧
    (record p stale d.indices).time = 1+visit d.indices (fun i => (p i).time+2) := by
  refine ⟨fun i => ?_,?_,record_time ..⟩
  · have h : i ∈ d.indices := by rw [←List.mem_toFinset,d.complete]; exact mem_univ _
    rw [record_slot,if_pos h]
    exact ok i
  rw [record_count p stale _ d.nodup,d.complete]
  congr 1
  ext i
  simp [ok]

end FastLDMI.Audit.OverlaySteps
