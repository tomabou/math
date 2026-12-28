import GMP.Graphic.Reader
import GMP.Graphic.Candidates

/-!
# Contributions after reversing one date

Ordinary contacts at the boundary of a child see only one level.
The exceptional contact to its own bud is handled by vanishing of
the whole restricted vector. The proof includes the case of an equal
exposure immediately below the branching node.
-/

namespace GMP.Graphic.Shell

open Matrix

variable {A : Type} {H K : Shell A} {e : A} {f : ℤ} {v : Vec H.I}

/-- Equivalence of two probes on upper-bounded solutions can be
certified entrywise. The optional auxiliary vector accounts for the
tip equations during the reverse substitutions. -/
def Equivalent (H : Shell A) (f : ℤ) (x y : Vec H.I) : Prop :=
  ∃ z : Vec H.I, (∀ i, z i ≠ 0 → H.prot i ∨ H.level i < f) ∧
    ∀ j, H.level j ≤ H.day-f → x j = (y + z ᵥ* H.M) j

theorem Equivalent.eval {x y : Vec H.I} (h : H.Equivalent f x y)
    (ok : H.Valid f v) (lo : H.Low f v) :
    x ⬝ᵥ v = y ⬝ᵥ v := by
  obtain ⟨z,hz,he⟩ := h
  have eq : z ⬝ᵥ H.M *ᵥ v = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases b : z i = 0
    · exact mul_eq_zero_of_left b _
    apply mul_eq_zero_of_right
    rcases hz i b with hi|hi
    · exact ok.protected_zero i hi
    · by_contra bad
      exact hi.not_ge (ok.above i bad)
  calc
    _ = (y + z ᵥ* H.M) ⬝ᵥ v := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases l : H.level j ≤ H.day-f
      · rw [he j l]
      · simp [lo j (not_le.mp l)]
    _ = _ := by rw [add_dotProduct,← dotProduct_mulVec,eq,add_zero]

theorem Equivalent.of_low {x y : Vec H.I} (h : ∀ j, H.level j ≤ H.day-f → x j = y j) :
    H.Equivalent f x y :=
  ⟨0,fun i hi => (hi rfl).elim,by simpa using h⟩

/-- An ordinary external contact or the exceptional internal incidence. -/
inductive Access (r : Restriction H K) (f : ℤ) (x : Vec K.I) : Prop where
  | regular : Above K.level (H.day-f) x → Access r f x
  | bud : H.day-f = r.base → (∀ i, r.base ≤ K.level i) → Access r f x

variable [Fintype A]

theorem Restriction.pick (r : Restriction H K) (h : Vec A) (n : H.Normal e f v)
    (low : H.ReadsLow e) (edge : Access r f (h ᵥ* K.rep)) :
    h ⬝ᵥ K.out (r.down v) = h ⬝ᵥ K.out (K.slice (H.day-f) (r.down v)) := by
  have lo := n.low low
  have hi := r.height.trans_lt n.above
  cases edge with
  | regular h₁ =>
    rw [out,out,dotProduct_mulVec,dotProduct_mulVec]
    exact at_level (r.upper lo) h₁
  | bud h₁ h₂ =>
    have hk := r.valid (r.occupied.trans hi) n.valid lo
    have late := r.earlier
    have z := hk.bud_zero (j := H.day-f) (by omega) (r.upper lo)
      (h₁.trans_lt r.occupied) (by rw [h₁]; exact h₂)
    have hh : K.slice (H.day-f) 0 = 0 := by funext i; simp [slice]
    rw [z,hh]

theorem Restriction.none (r : Restriction H K) (h : Vec A) (n : H.Normal e f v)
    (low : H.ReadsLow e) (edge : Access r f (h ᵥ* K.rep)) (ne : K.t ≠ H.day-f) :
    h ⬝ᵥ K.out (r.down v) = 0 := by
  have lo := n.low low
  have hk := r.valid (r.occupied.trans (r.height.trans_lt n.above)) n.valid lo
  have late := r.earlier
  rw [r.pick h n low edge,hk.slice_eq (by omega) (r.upper lo)]
  simp [ne,out]

theorem Restriction.hit (r : Restriction H K) (h : Vec A) (n : H.Normal e f v)
    (low : H.ReadsLow e) (edge : Access r f (h ᵥ* K.rep)) (eq : K.t = H.day-f)
    (c : A) (inside : r.inside c) (reader : K.Reader c) :
    h ⬝ᵥ K.out (r.down v) = (h ⬝ᵥ K.exposure) * H.out v c := by
  have lo := n.low low
  have hi := r.height.trans_lt n.above
  have hb := r.occupied.trans hi
  have hk := r.valid hb n.valid lo
  have late := r.earlier
  rw [r.pick h n low edge,hk.read_slice reader hi (by omega) (r.upper lo) eq,
    r.original hb lo inside, dotProduct_smul, smul_eq_mul, mul_comm]

theorem Step.zero (a : Step H K e) (h : Vec A) (n : H.Normal e f v)
    (reader : K.ReadsLow e) (edge : Access a.toRestriction f (h ᵥ* K.rep)) :
    h ⬝ᵥ K.out (a.down v) = 0 := by
  have low := a.reads reader
  by_cases eq : K.t = H.day-f
  · have lo := n.low low
    have hk := (a.move n reader).valid
    have late := a.earlier
    have hz := a.disappear n reader (eq.symm.trans a.same)
    rw [a.pick h n low edge,hk.slice_eq (by omega) (a.upper lo)]
    simp [eq,hz,out]
  · exact a.none h n low edge eq

end GMP.Graphic.Shell
