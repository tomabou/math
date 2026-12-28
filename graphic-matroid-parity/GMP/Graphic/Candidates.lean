import GMP.Panels.Geometry

/-!
# The unique possible contribution below an incoming level

The complementary level j = D - f is used when f is strictly larger
than the current exposure. The fixed multiplicity argument counts
positions (a child counts once), including the inherited start. In
particular a same-height child consumes the whole budget whenever
the test lies strictly above its base and below the exposure.
-/

namespace GMP.Panels.Geometry.Frame

open UMP.Shell.Fold

variable {A : Type} {D f j : ℕ} (F : Frame D A)

/-- The start is represented by none, an advance by some g. -/
def positions (j : ℕ) : List (Option (Gate D A)) :=
  (if F.start = j then [none] else []) ++
    (F.gates.filter (fun g => g.u == j)).map some

theorem start_mem_iff : none ∈ F.positions j ↔ F.start = j := by
  by_cases h : F.start = j <;> simp [positions,h]

theorem gate_mem_iff (g : Gate D A) :
    some g ∈ F.positions j ↔ g ∈ F.gates ∧ g.u = j := by
  by_cases h : F.start = j <;> simp [positions,h]

theorem no_entry (hf : F.height < f) (eq : j + f = D)
    {g : Gate D A} (hg : g ∈ F.gates) : j < D - g.t := by
  have := F.child_le hg
  have := g.step
  omega

private theorem endpoint_charge (g : Gate D A) :
    (if g.u == j then 1 else 0) ≤ g.gain (mark D j) := by
  have h := g.step
  by_cases he : g.u = j
  · simp only [he,beq_self_eq_true,ite_true]
    unfold Gate.gain mark
    split_ifs <;> omega
  · simp [he]

private theorem count_low (s : List (Gate D A)) (j : ℕ) :
    (s.filter (fun g => g.u == j)).length ≤ (s.map (Gate.gain (mark D j))).sum := by
  induction s with
  | nil => simp
  | cons g s ih =>
    have hc := endpoint_charge (j := j) g
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split <;> simp_all only [List.length_cons,ite_true] <;> omega

theorem unique (hf : F.height < f) (eq : j + f = D) :
    (F.positions j).length ≤ 1 := by
  have h := folded F.matched j
  have ht : mark D j F.height ≤ 1 := by unfold mark; split_ifs <;> omega
  have hs : (if F.start = j then [none] else [] : List (Option (Gate D A))).length ≤
      mark D j F.start := by
    unfold mark
    split_ifs <;> simp ; omega
  have := count_low F.gates j
  rw [positions,List.length_append,List.length_map]
  omega

theorem high_empty (hj : F.height < j) : F.positions j = [] := by
  by_contra bad
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ bad
  cases x with
  | none =>
    have := F.start_le
    rw [start_mem_iff] at hx
    omega
  | some g =>
    rw [gate_mem_iff] at hx
    have := F.child_le hx.1
    omega

private theorem charge_absent {s : List (Gate D A)}
    (h : (s.map (Gate.gain (mark D j))).sum = 0) :
    s.filter (fun g => g.u == j) = [] := by
  have := count_low s j
  exact List.length_eq_zero_iff.mp (by omega)

/-- On the route through a child of height t, the only possible
index is the child itself, in the boundary case j = t. -/
theorem skip (hf : F.height < f) (eq : j + f = D)
    {g : Gate D A} (hg : g ∈ F.gates) (high : g.u = F.height)
    (past : g.t < j) :
    F.positions j = if j = F.height then [some g] else [] := by
  obtain ⟨u,v,e⟩ := List.append_of_mem hg
  have hm := folded F.matched j
  rw [e,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hm
  have full : g.gain (mark D j) = mark D j F.height := by
    unfold Gate.gain mark
    split_ifs <;> omega
  rw [full] at hm
  have hu := charge_absent (s := u) (j := j) (by omega)
  have hv := charge_absent (s := v) (j := j) (by omega)
  have hz : mark D j F.start = 0 := by omega
  have ne : F.start ≠ j := by unfold mark at hz; split_ifs at hz <;> omega
  rw [positions,e,List.filter_append,List.filter_cons,hu,hv]
  by_cases h : j = F.height
  · simp only [ne, ite_false]; simp [high, h]
  · simp [ne, high, h, Ne.symm h]

theorem skip_start (hs : F.start = F.height) :
    F.positions j = if j = F.height then [none] else [] := by
  rw [positions,F.inherited hs,hs]
  simp [eq_comm]

end GMP.Panels.Geometry.Frame
