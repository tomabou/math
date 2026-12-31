import Rank2.RankSplit

/-!
# Simulating a scalar over an algebraic extension
A small matrix represents x on coordinate i if its i-th column in splitting
coordinates is x times a unit vector. Splitting is only used in the proof.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Matrix
variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]

abbrev Sq (I K : Type) := Matrix I I K

structure Spectrum (I K L : Type) [Fintype I] [DecidableEq I] [Field K] [Field L] where
  φ : Sq I K →+* Sq I L
  inj : Function.Injective φ

namespace Spectrum
variable (s : Spectrum I K L)

def See (i : I) (A : Sq I K) (x : L) : Prop :=
  ∀ j, s.φ A j i = if j = i then x else 0

def Live (E : Sq I K) (i : I) := s.See i E 1
def Gone (E : Sq I K) (i : I) := ∀ j, s.φ E i j = 0
def Valid (E : Sq I K) := E ≠ 0 ∧ ∀ i, s.Live E i ∨ s.Gone E i

theorem see_zero (i : I) : s.See i 0 0 := by intro j; simp
theorem see_one (i : I) : s.See i 1 1 := by intro j; simp [Matrix.one_apply]

theorem valid_one [Nonempty I] : s.Valid 1 :=
  ⟨one_ne_zero,fun i => .inl (s.see_one i)⟩

variable {s} {E A B P : Sq I K} {i : I} {x y : L}

theorem See.add (ha : s.See i A x) (hb : s.See i B y) : s.See i (A+B) (x+y) := by
  intro j
  rw [map_add, Matrix.add_apply,ha j,hb j]
  split <;> simp

theorem See.sub (ha : s.See i A x) (hb : s.See i B y) : s.See i (A-B) (x-y) := by
  intro j
  rw [map_sub, Matrix.sub_apply,ha j,hb j]
  split <;> simp

theorem See.col (ha : s.See i A x) (B : Sq I K) (j : I) :
    s.φ (B*A) j i = s.φ B j i * x := by
  simp [Matrix.mul_apply,ha _]

theorem See.mul (ha : s.See i A x) (hb : s.See i B y) : s.See i (A*B) (x*y) := by
  intro j
  rw [hb.col,ha j]
  split <;> simp

theorem See.unique (ha : s.See i A x) (hb : s.See i A y) : x = y := by
  simpa using (ha i).symm.trans (hb i)

theorem Live.not_gone (h : s.Live E i) : ¬ s.Gone E i := by
  intro hg
  have he := h i
  simp [hg i] at he

theorem Valid.ex (h : s.Valid E) : ∃ i, s.Live E i := by
  by_contra! hh
  apply h.1
  apply s.inj
  ext i j
  rw [(h.2 i).resolve_left (hh i) j, map_zero]
  rfl

theorem Gone.mul_right (h : s.Gone E i) (A : Sq I K) : s.Gone (E*A) i := by
  intro j
  simp [Matrix.mul_apply,h _]

theorem Gone.sub (h : s.Gone E i) (h' : s.Gone A i) : s.Gone (E-A) i := by
  intro j
  simp [h _,h' _]

/-- P is a selected inverse of A E. -/
def restrict (E A P : Sq I K) := E - E*P*(A*E)

omit [DecidableEq I] in
theorem restrict_kills (hp : A*E*P*(A*E) = A*E) : A * restrict E A P = 0 := by
  rw [restrict, Matrix.mul_sub, ← Matrix.mul_assoc A (E*P), ← Matrix.mul_assoc A E P,hp,sub_self]

theorem restrict_gone (h : s.Gone E i) (A P : Sq I K) : s.Gone (restrict E A P) i :=
  h.sub ((h.mul_right _).mul_right _)

theorem restrict_live (h : s.Live E i) (ha : s.See i A 0) (P : Sq I K) :
    s.Live (restrict E A P) i := by
  have hz : s.See i (A*E) 0 := by simpa using ha.mul (show s.See i E 1 from h)
  intro j
  rw [restrict, map_sub, Matrix.sub_apply, hz.col, mul_zero,sub_zero,h j]

theorem restrict_inverse (h : s.Live E i) (ha : s.See i A x) (hz : restrict E A P = 0) :
    x ≠ 0 ∧ s.See i (E*P) x⁻¹ := by
  have hx : x ≠ 0 := by
    rintro rfl
    have hw := restrict_live h ha P
    rw [hz] at hw
    exact zero_ne_one ((s.see_zero i).unique hw)
  have he : s.See i (A*E) x := by simpa using ha.mul (show s.See i E 1 from h)
  refine ⟨hx,fun j => ?_⟩
  have hi := he.col (E*P) j
  rw [← sub_eq_zero.mp hz, h j] at hi
  by_cases hj : j = i
  · rw [ite_eq_left hj, ← one_div,eq_div_iff hx]
    simpa [hj] using hi.symm
  · rw [ite_eq_right hj]
    exact (mul_eq_zero.mp (by simpa [hj] using hi.symm :
      s.φ (E*P) j i * x = 0)).resolve_right hx


variable {u : I → L}

theorem row_restrict (h : s.Valid E) (ha : ∀ i, s.Live E i → s.See i A (u i))
    (hp : A*E*P*(A*E) = A*E) (i j : I) :
    u i * s.φ (restrict E A P) i j = 0 := by
  calc
    _ = ∑ k, (if i = k then u k else 0) * s.φ (restrict E A P) k j := by simp
    _ = ∑ k, s.φ A i k * s.φ (restrict E A P) k j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases h.2 k with hk|hk
      · rw [ha k hk i]
      · rw [restrict_gone hk A P j,mul_zero,mul_zero]
    _ = s.φ (A * restrict E A P) i j := by rw [map_mul, Matrix.mul_apply]
    _ = 0 := by rw [restrict_kills hp,map_zero]; rfl

theorem valid_restrict (h : s.Valid E) (ha : ∀ i, s.Live E i → s.See i A (u i))
    (hp : A*E*P*(A*E) = A*E) (hne : restrict E A P ≠ 0) : s.Valid (restrict E A P) := by
  refine ⟨hne,fun i => ?_⟩
  rcases h.2 i with hi|hi
  · by_cases hz : u i = 0
    · exact .inl (restrict_live hi (hz ▸ ha i hi) _)
    · exact .inr (fun j => (mul_eq_zero.mp (row_restrict h ha hp i j)).resolve_left hz)
  · exact .inr (restrict_gone hi A P)

theorem live_restrict (h : s.Valid E) (ha : ∀ i, s.Live E i → s.See i A (u i))
    (hp : A*E*P*(A*E) = A*E) (hi : s.Live (restrict E A P) i) :
    s.Live E i ∧ u i = 0 := by
  refine ⟨(h.2 i).resolve_right (fun hh => hi.not_gone (restrict_gone hh A P)),?_⟩
  have e := row_restrict h ha hp i i
  simpa [hi i] using e

/-- Computed data for zero-testing and division. If the restricted matrix
is nonzero, we deliberately keep its range and return zero. Otherwise
division by A is valid on every remaining coordinate. -/
def split [DecidableEq K] (E A P : Sq I K) : Sq I K × Bool × Sq I K :=
  if restrict E A P = 0 then (E,false,E*P) else (restrict E A P,true,0)

theorem split_spec [DecidableEq K] [DecidableEq L] (h : s.Valid E)
    (ha : ∀ i, s.Live E i → s.See i A (u i))
    (hp : A*E*P*(A*E) = A*E) :
    let r := split E A P
    s.Valid r.1 ∧ ∀ i, s.Live r.1 i →
      s.Live E i ∧ r.2.1 = decide (u i = 0) ∧ s.See i r.2.2 (u i)⁻¹ := by
  unfold split
  split
  next he =>
    refine ⟨h,fun i hi => ?_⟩
    obtain ⟨hz,hi'⟩ := restrict_inverse hi (ha i hi) he
    exact ⟨hi,by simp [hz],hi'⟩
  next he =>
    refine ⟨valid_restrict h ha hp he,fun i hi => ?_⟩
    obtain ⟨hl,hz⟩ := live_restrict h ha hp hi
    exact ⟨hl,by simp [hz],by simpa [hz] using s.see_zero i⟩

end Spectrum
end Rank2.Extension
