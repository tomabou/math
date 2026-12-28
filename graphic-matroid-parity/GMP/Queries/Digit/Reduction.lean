import GMP.Queries.Digit.Stage

/-!
# Reconstruction from representatives and closed walks

No probabilistic test is involved. A nonzero raw score on a closed
walk contains an actual witness, and testing all representatives
suffices when every final walk has score zero.
-/

namespace GMP.Queries.Digit

structure Result (R : Type) where
  keep : List R
  final : List (Walk R)
  deriving Repr

variable {R : Type} {F j N d : ℕ} {r g : R → Bit} {p : ℕ → Bit} {xs : List (Walk R)}

def tower (F N : ℕ) : ℕ → ℕ → List (Walk R) → Result R
  | 0, _, s => ⟨[],s⟩
  | d+1, j, s =>
    let rest := tower F N d (j+1) (after F j N s)
    ⟨marked F j N s ++ rest.keep, rest.final⟩

def reduce (F N d : ℕ) (ends : R → ℕ × ℕ) (s : List R) :=
  tower F N d 0 (s.map (edge ends))

private theorem tower_trace (pos : 0 < F) (tr : ∀ w ∈ xs, Trace p r g w) :
    ∀ w ∈ (tower F N d j xs).final, Trace p r g w := by
  induction d generalizing j xs with
  | zero => exact tr
  | succ d ih => exact ih (trace_after (j := j) (N := N) pos tr)

private theorem tower_level (pos : 0 < F) (lv : ∀ w ∈ xs, Level F j N w) :
    ∀ w ∈ (tower F N d j xs).final, Level F (j+d) N w := by
  induction d generalizing j xs with
  | zero => exact lv
  | succ d ih =>
    rw [show j+(d+1) = (j+1)+d by omega]
    exact ih (level_after pos lv)

private theorem tower_zero (pos : 0 < F) (lv : ∀ w ∈ xs, Level F j N w)
    (head : ∀ i ∈ (tower F N d j xs).keep, r i = 0)
    (final : ∀ w ∈ (tower F N d j xs).final, score r w = 0) :
    ∀ w ∈ xs, score r w = 0 := by
  induction d generalizing j xs with
  | zero => exact final
  | succ d ih =>
    change ∀ i ∈ marked F j N xs ++ (tower F N d (j+1) (after F j N xs)).keep, r i = 0 at head
    rw [List.forall_mem_append] at head
    exact lift_zero pos lv head.1 (ih (level_after pos lv) head.2 final)

private theorem tower_bound (pos : 0 < F) (lv : ∀ w ∈ xs, Level F j N w) :
    (tower F N d j xs).keep.length + N*F*2^j ≤ N*F*2^(j+d) ∧
    (tower F N d j xs).final.length ≤ xs.length := by
  induction d generalizing j xs with
  | zero => simp [tower]
  | succ d ih =>
    obtain ⟨a,b⟩ := ih (level_after pos lv)
    refine ⟨?_,b.trans (after_size _ _ _ _)⟩
    simp only [tower,List.length_append]
    have count := marks_size lv
    rw [show j+(d+1) = (j+1)+d by omega]
    rw [pow_succ 2 j, ← Nat.mul_assoc] at a
    omega

theorem carry_rows {w : Walk R} {i : R} (pos : 0 < F)
    (hw : w ∈ after F j N xs) (hi : i ∈ w.rows) :
    ∃ u ∈ xs, i ∈ u.rows := by
  obtain ⟨a,ha,b,hb,rfl,_⟩ := carry pos hw
  simp only [join,List.mem_append,List.mem_reverse] at hi
  exact hi.elim (fun h => ⟨a,ha,h⟩) (fun h => ⟨b,hb,h⟩)

private theorem tower_origin {s : List R} (pos : 0 < F)
    (input : ∀ u ∈ xs, ∀ i ∈ u.rows, i ∈ s) :
    (∀ i ∈ (tower F N d j xs).keep, i ∈ s) ∧
    ∀ w ∈ (tower F N d j xs).final, ∀ i ∈ w.rows, i ∈ s := by
  induction d generalizing j xs with
  | zero => exact ⟨by simp [tower],input⟩
  | succ d ih =>
    have p : ∀ u ∈ after F j N xs, ∀ i ∈ u.rows, i ∈ s := by
      intro u hu i hi
      obtain ⟨t,ht,h⟩ := carry_rows pos hu hi
      exact input t ht i h
    obtain ⟨a,b⟩ := ih (j := j+1) p
    refine ⟨?_,b⟩
    intro i hi
    rw [tower] at hi
    rcases List.mem_append.mp hi with e|e
    · obtain ⟨k,_,hk⟩ := mem_collect.mp e
      obtain ⟨t,ht,h⟩ := first_mem hk
      exact input t (mem_bucket.mp ht).1 i h
    · exact a i e

/-- The cost-independent combinatorial contract for a digit reduction. -/
structure Valid (F N d : ℕ) (s : List R) (p : ℕ → Bit) (r g : R → Bit) (a : Result R) : Prop where
  keep : a.keep.length + N*F ≤ N*F*2^d
  count : a.final.length ≤ s.length
  origin : ∀ i ∈ a.keep, i ∈ s
  contained : ∀ w ∈ a.final, ∀ i ∈ w.rows, i ∈ s
  short : ∀ w ∈ a.final, w.rows.length ≤ 2^d
  closed : ∀ w ∈ a.final, w.src = w.dst
  trace : ∀ w ∈ a.final, Trace p r g w
  complete : (∀ i ∈ a.keep, r i = 0) →
    (∀ w ∈ a.final, score g w = 0) → ∀ i ∈ s, r i = 0

theorem reduce_spec (pos : 0 < F) (cover : N ≤ F^d)
    (ends : R → ℕ × ℕ) (s : List R)
    (names : ∀ i ∈ s, (ends i).1 < N ∧ (ends i).2 < N)
    (label : ∀ i ∈ s, r i = g i + p (ends i).1 + p (ends i).2) :
    Valid F N d s p r g (reduce F N d ends s) := by
  have initial : ∀ w ∈ s.map (edge ends), Level F 0 N w := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact Level.initial (names i hi)
  have tr : ∀ w ∈ s.map (edge ends), Trace p r g w := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    rw [Trace,score_edge,score_edge]
    exact label i hi
  have origin : ∀ u ∈ s.map (edge ends), ∀ i ∈ u.rows, i ∈ s := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    simpa [edge] using hi
  have t := tower_trace (d := d) (N := N) (j := 0) pos tr
  have levels := tower_level (d := d) pos initial
  rw [zero_add] at levels
  obtain ⟨a,b⟩ := tower_origin (d := d) (N := N) (j := 0) pos origin
  obtain ⟨u,v⟩ := tower_bound (d := d) pos initial
  simp only [pow_zero,Nat.mul_one,Nat.zero_add,List.length_map] at u v
  refine ⟨u,v,a,b,fun w hw => (levels w hw).short,
    fun w hw => (levels w hw).closed cover,t,?_⟩
  intro h₁ h₂ i hi
  have hz (w : Walk R) (hw : w ∈ (reduce F N d ends s).final) : score r w = 0 :=
    ((t w hw).closed ((levels w hw).closed cover)).trans (h₂ w hw)
  simpa using tower_zero pos initial (d := d) h₁ hz (edge ends i) (List.mem_map.mpr ⟨i,hi,rfl⟩)

theorem Valid.witness {s : List R} {a : Result R} (v : Valid F N d s p r g a)
    {w : Walk R} (hw : w ∈ a.final) (nonzero : score g w ≠ 0) :
    ∃ i ∈ w.rows, i ∈ s ∧ r i ≠ 0 := by
  by_contra h
  apply nonzero
  rw [← (v.trace w hw).closed (v.closed w hw)]
  apply score_zero
  intro i hi
  by_contra bad
  exact h ⟨i,hi,v.contained w hw i hi,bad⟩

end GMP.Queries.Digit
