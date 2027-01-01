import FastLDMI.HI.Frozen
import FastLDMI.HI.Round

/-!
# Integer level identities at the frozen table

The physical pair sum uses the common time of both endpoints. On an
auxiliary pair, the bud is outside precisely the cuts crossed by that pair.
-/

namespace FastLDMI.HI.Frozen
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] [Fintype T] [Fintype I] [Fintype R]
    {F : Frozen T I R K} {M : Mat (Axes T I) K} {d : ℕ}

namespace Valid
variable (v : F.Valid M d)
include v

theorem root_time (u : T) : F.time d (root u) = d := by
  have h : Clear F.cuts (root u) := fun e he => (v.dual.proper e he).no_root u
  change (d : ℤ) - charge F.cuts (root u) = d
  rw [h.charge_zero,sub_zero]

theorem root_level (u : T) : F.level d (root u) = 0 := by
  rw [level,v.dual.terminal,v.root_time,neg_add_cancel]

theorem pair_time (i : I) : F.time d (fst i) = F.time d (snd i) := by
  unfold time mass
  congr 2
  apply List.map_congr_left
  intro e he
  simp only [(v.dual.proper e he).real i]

theorem pair_level (i : I) :
    F.level d (fst i) + F.level d (snd i) = 2 * (F.time d (fst i) + 1) := by
  rw [level,level,← v.pair_time]
  have := v.dual.real i
  omega

theorem aux_level {j : R} (m : j ∈ F.used) :
    F.level d (bud j) + F.level d (tip j) = 2 * F.joint d (bud j) (tip j) := by
  have h := v.dual.auxiliary j m
  rw [F.distance d] at h
  unfold level
  omega

omit v [Fintype T] [Fintype I] [Fintype R] in
theorem bud_mem {e : Finset (V T I R)} {a : Finset R} (p : ProperCut a e)
    {j : R} (m : bud j ∈ e) : tip j ∈ e := by
  obtain ⟨r,g,b,_,_,_,rfl⟩ := p
  simp at m
  exact mem_insert_of_mem (mem_tip.mpr m)

theorem aux_joint (j : R) : F.joint d (bud j) (tip j) = F.time d (bud j) := by
  unfold joint time overlap mass
  congr 2
  apply List.map_congr_left
  intro e he
  have := bud_mem (j := j) (v.dual.proper e he)
  by_cases m : bud j ∈ e.1
  · simp [m,this m]
  · simp [m]

theorem on_shell {e : Finset (V T I R) × ℕ} (h : e ∈ F.cuts)
    {j : R} (split : splits e.1 j) :
    0 ≤ F.level d (tip j) ∧ F.level d (tip j) < F.atCut d e.1 :=
  ⟨(v.span e h _ split).1,(v.span e h _ split).2.1⟩

end Valid
end FastLDMI.HI.Frozen
