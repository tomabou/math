import Rank2.Forest.CrossList
import Rank2.Forest.CapFlags

/-! Capping the number of partners uses only the discrete results
of the paid dense search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Archive
open Internal Circuit
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {O : Memory m p}
    {C : Mid m K} {b : Right m K}
    {l : Positions O}

def available (l : Positions O) (i j : O.nodes) := (l i j).isSome

def found (l : Positions O) (i : O.nodes) : Finset O.nodes :=
  CapList.flagged (available l i)


def priority (O : Memory m p) (i : O.nodes) := (O.forest.tree i).root.val

def sweep (l : Positions O) (i : O.nodes) :=
  (serial (priority O)).filter (available l i)

theorem nodup (l : Positions O) (i : O.nodes) : (sweep l i).Nodup := by
  apply List.Nodup.filter
  unfold serial
  split
  · next h => exact List.nodup_ofFn.mpr h.choose.injective
  · exact Finset.nodup_toList _

theorem size_sweep (l : Positions O) (i : O.nodes) :
    (sweep l i).length = (found l i).card := by
  have h : (sweep l i).toFinset = found l i := by
    ext j
    simp [sweep,found,CapList.flagged]
  rw [← h,List.toFinset_card_of_nodup (nodup l i)]

def kept (l : Positions O) (i : O.nodes) :=
  (sweep l i).take (count (O.forest.set i))

def quota (l : Positions O) : Routes O := fun i => (kept l i).toFinset

theorem quota_sub (l : Positions O) (i : O.nodes) : quota l i ⊆ found l i := by
  intro j hj
  have h := List.mem_of_mem_take (List.mem_toFinset.mp hj)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(List.mem_filter.mp h).2⟩

theorem quota_size (l : Positions O) (i : O.nodes) :
    (quota l i).card = min (count (O.forest.set i)) (found l i).card := by
  rw [quota,kept,List.toFinset_card_of_nodup (nodup l i).take,List.length_take,size_sweep]

def retain {A : Wire} (l : Positions O) : Select A (Routes O) :=
  Flow.collect fun i =>
    (CapList.scan (available l i) (serial (priority O)) (count (O.forest.set i))).bind fun r => .label r.1.toFinset

theorem retained_lists [DecidableEq K] {A : Wire} (g : Gauge K) (x : A K) (l : Positions O) :
    Selects g (retain l) x (fun t => t = quota l) (m*(8*m+4)) 0 := by
  have hi (i : O.nodes) := CapList.scanned g x (available l i) (serial (priority O)) (count (O.forest.set i))
  simp only [serial_length] at hi
  have hh : Fintype.card O.nodes ≤ m := O.cover.bound.trans (Charge.count_le _)
  refine (Selects.collect (U:=fun i t => t = quota l i)
    (v:=fun _ => 8*Fintype.card O.nodes+4)
    (fun i => (hi i).map (k:=fun r => r.1.toFinset) (fun _ h => congrArg (fun r => r.1.toFinset) h))).change
      (fun _ h => funext h) |>.weaken ?_ le_rfl
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact Nat.mul_le_mul hh (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _)

def read (l : Positions O) (i : O.nodes) (j : ↥(quota l i)) : Position O i j.val :=
  (l i j.val).get (Finset.mem_filter.mp (quota_sub l i j.property)).2

theorem Listed.entry {i j : O.nodes} {t : Position O i j}
    (h : Listed O C b l) (he : l i j = some t) :
    O.forest.crosses C b (O.forest.inPivot i) i j ∧ Value O C b i j t ≠ 0 := by
  have hh := h i j
  rw [he,Placed] at hh
  exact ⟨⟨hh.1,coord t.1,coord t.2,t.1.1.property,t.2.1.property,hh.2⟩,hh.2⟩

theorem Listed.partners (h : Listed O C b l) (i : O.nodes) :
    O.forest.Partners C b (O.forest.inPivot i) i (quota l i) := by
  have hf : ∀ j ∈ quota l i, O.forest.crosses C b (O.forest.inPivot i) i j := by
    intro j hj
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp
      (Finset.mem_filter.mp (quota_sub l i hj)).2
    exact (h.entry ht).1
  have hh : ∀ j, O.forest.crosses C b (O.forest.inPivot i) i j → j ∈ found l i := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    unfold available
    cases he : l i j
    · have ht := h i j
      rw [he,Placed] at ht
      exact (ht hj).elim
    · rfl
  have hn : (quota l i).card = min (count (O.forest.set i)) (found l i).card :=
    quota_size _ _
  refine ⟨hn.le.trans (min_le_left ..),hf,?_⟩
  rcases le_total (count (O.forest.set i)) (found l i).card with hs|hs
  · exact Or.inl (hn.trans (min_eq_left hs))
  rw [show quota l i = found l i from Finset.eq_of_subset_of_card_le (quota_sub _ _) (by rw [hn,min_eq_right hs])]
  exact Or.inr hh

theorem Listed.reads (h : Listed O C b l) (i : O.nodes) (j : ↥(quota l i)) :
    (detector b (O.forest.inPivot i) (coord (read l i j).1)*C*O.forest.Q C b)
      () (coord (read l i j).2) ≠ 0 := by
  rw [Matrix.mul_assoc,detector_apply]
  exact (h.entry (show l i j.val = some (read l i j) from (Option.some_get _).symm)).2

end Rank2.Forest.Archive
