import GMP.Time.Search.CliffList

/-!
# Every selected parent occurs once and no others occur
-/

namespace GMP.Search.Cliff

open GMP.Cost GMP.Queries.Digit

namespace Strip

variable {p : Strip} {i j k h : ℕ} {l : List Zone} {f : Zone → List ℕ}

theorem Trail.le (q : p.Trail i l j) : i ≤ j := by
  induction q with
  | nil => exact le_rfl
  | span | branch | finish => exact Nat.le_add_right ..
  | concat _ _ a b => exact a.trans b

theorem Trail.valid (q : p.Trail i l j) : ∀ z ∈ l, p.validZone z := by
  induction q with
  | nil | finish => simp
  | @span i h a u e =>
    intro z g
    unfold only at g
    split at g
    · rename_i d
      exact .inl ⟨i,h,a,⟨u,e⟩,d,List.mem_singleton.mp g⟩
    contradiction
  | @branch i a u =>
    intro z g
    unfold only at g
    split at g
    · rename_i d
      exact .inr ⟨i,a,u,d,List.mem_singleton.mp g⟩
    contradiction
  | concat _ _ a b =>
    exact fun z h => (List.mem_append.mp h).elim (a z) (b z)

theorem Trail.decode (q : p.Trail i l j) (e : p.Expands f) :
    l.flatMap f = p.path i j := by
  induction q with
  | nil => simp [path]
  | span a q d => exact expand_span e a ⟨q,d⟩
  | @branch i a _ =>
    by_cases q : (p.score (i+1)).2 = p.owner <;>
      simp [only,q,path,List.range'_succ,keep,a,e.branch _ a]
  | @finish i endAt => simp [path,List.range'_succ,keep,not_lt.mpr endAt]
  | concat u v a b => rw [List.flatMap_append,a,b,path_append p u.le v.le]

theorem mem_path (p : Strip) (i j w : ℕ) :
    w ∈ p.path i j ↔ ∃ t, i < t ∧ t ≤ j ∧ t < p.length ∧ p.selected t ∧ p.node t = w := by
  simp only [path,List.mem_map,List.mem_filter,keep,decide_eq_true_eq,selected]
  constructor
  · rintro ⟨t,⟨g,u,v⟩,q⟩
    have := window g
    exact ⟨t,this.1,by omega,u,v,q⟩
  rintro ⟨t,a,b,c,d,q⟩
  exact ⟨t,⟨List.mem_range'.mpr ⟨t-i-1,by omega,by rw [one_mul]; omega⟩,c,d⟩,q⟩

theorem Trail.cover (q : p.Trail 0 l j) (v : p.length ≤ j) (e : p.Expands f) (w : ℕ) :
    w ∈ l.flatMap f ↔ ∃ i, 0 < i ∧ i < p.length ∧ p.selected i ∧ p.node i = w := by
  rw [q.decode e,mem_path]
  exact ⟨fun ⟨i,a,_,b,c,d⟩ => ⟨i,a,b,c,d⟩,
    fun ⟨i,a,b,c,d⟩ => ⟨i,a,b.le.trans v,b,c,d⟩⟩

end Strip

end GMP.Search.Cliff

