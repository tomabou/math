import UMP.ShellFold
import GMP.Panels.Front

/-!
# Counting the original coordinates of a projected exit

After reversal of the insertions of the last date, one start remains,
possibly an inherited child exit. The remaining input pairs and moved
children are advances in the sense of UMP.Shell.Fold. We use only the
level permutation from one matching. Its list of possible coordinates
works for every coefficient of the contracted expansion, even when
several nonzero terms cancel. A strict child reaching the ceiling
accounts for the entire exposure.
-/

namespace GMP.Panels.Geometry

open UMP.Shell.Fold

variable {A : Type} {D f p : ℕ}

/-- All fields refer to the projected problem at this shell, with direct
child vectors expressed in the original coordinates. -/
structure Frame (D : ℕ) (A : Type) where
  start : ℕ
  first : List A
  gates : List (Gate D A)
  height : ℕ
  firstBound : first.length ≤ 2
  valid : ∀ g ∈ gates, g.Local
  matched : Matched [start] [height] gates

namespace Frame

variable (F : Frame D A)

/-- The start has no coordinates when it is an auxiliary test or split tip. -/
def candidates : List A :=
  (if F.start = F.height then F.first else []) ++ F.gates.flatMap (Gate.terminals F.height)

theorem start_le : F.start ≤ F.height := by
  have := exposure F.matched
  omega

theorem start_lt_of_mem {g : Gate D A} (hg : g ∈ F.gates) : F.start < F.height := by
  have hs := exposure F.matched
  obtain ⟨u,v,e⟩ := List.append_of_mem hg
  rw [e,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hs
  have := g.step
  omega

theorem inherited (eq : F.start = F.height) : F.gates = [] := by
  cases h : F.gates with
  | nil => rfl
  | cons g s =>
    have := F.start_lt_of_mem (g := g) (by simp [h])
    omega

theorem inherited_only (eq : F.start = F.height) : F.candidates = F.first := by
  simp [candidates,eq,F.inherited eq]

theorem two : F.candidates.length ≤ 2 := by
  by_cases h : F.start = F.height
  · rw [F.inherited_only h]
    exact F.firstBound
  · simpa [candidates,h] using terminal_bound F.matched F.valid

theorem child_le {g : Gate D A} (hg : g ∈ F.gates) : g.u ≤ F.height := by
  have hs := folded F.matched g.u
  have h₁ := (F.valid g hg).1
  have h₂ := g.step
  obtain ⟨u,v,e⟩ := List.append_of_mem hg
  rw [e,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hs
  unfold Gate.gain mark at hs
  split_ifs at hs <;> omega

private theorem no_terminal {s : List (Gate D A)}
    (valid : ∀ g ∈ s, g.Local)
    (zero : (s.map (Gate.gain (mark D f))).sum = 0) :
    s.flatMap (Gate.terminals f) = [] := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at zero
    have h₁ := (valid g List.mem_cons_self).1
    have h₂ := g.step
    have h₃ := g.bound
    have h₄ := zero.1
    have ne : g.u ≠ f ∧ D - g.t ≠ f := by
      unfold Gate.gain mark at h₄
      split_ifs at h₄ <;> omega
    rw [List.flatMap_cons,ih (fun i hi => valid i (List.mem_cons_of_mem _ hi)) zero.2]
    simp [Gate.terminals,ne.1,ne.2]

/-- A moved child has strictly earlier date, hence a strict ceiling.
If its low exit occurs at the target, all other contributions vanish. -/
theorem child_only {g : Gate D A} (hg : g ∈ F.gates) (early : g.t + g.u < D)
    (eq : g.u = F.height) : F.candidates = g.low := by
  obtain ⟨u,v,e⟩ := List.append_of_mem hg
  have hs := folded F.matched F.height
  rw [e,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hs
  have full : g.gain (mark D F.height) = mark D F.height F.height := by
    have := g.step
    unfold Gate.gain mark
    split_ifs <;> omega
  rw [full] at hs
  have hu := no_terminal (s := u) (f := F.height)
    (fun i hi => F.valid i (by rw [e]; exact List.mem_append_left _ hi)) (by omega)
  have hv := no_terminal (s := v) (f := F.height)
    (fun i hi => F.valid i (by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hi)))
    (by omega)
  have ne : D - g.t ≠ F.height := by omega
  have hfe := (F.start_lt_of_mem hg).ne
  simp [candidates,hfe,e,hu,hv,Gate.terminals,eq,ne]

end Frame

end GMP.Panels.Geometry
