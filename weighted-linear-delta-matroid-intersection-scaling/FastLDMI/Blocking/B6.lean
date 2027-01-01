import FastLDMI.Blocking.B5

/-!
Turning a two-position witness into the signed cofactor direction
in (B6). We use the one-dimensional null space of a regular deletion
so neither signs of permutations nor division by two enter the
witness reconstruction.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset
noncomputable section

variable {U V K : Type} [Field K] [DecidableEq U] [Fintype U] {A : Mat U K}
  {t : ℤ} {P : Finset U} {o x y : U} {i : U}

def bend (A : Mat U K) (o x y : U) (j : U) :=
  A o x * basis y j - A o y * basis x j

omit [Fintype U] in
theorem bend_left (ne : x ≠ y) : bend A o x y x = -A o y := by
  simp [bend,basis,ne]

omit [Fintype U] in
theorem bend_right (ne : x ≠ y) : bend A o x y y = A o x := by
  simp [bend,basis,ne.symm]

omit [Fintype U] in
theorem bend_supported (hx : x ∈ P) (hy : y ∈ P) : Supp P (bend A o x y) := by
  intro i hi
  have nx : i ≠ x := fun e => hi (e ▸ hx)
  have ny : i ≠ y := fun e => hi (e ▸ hy)
  simp [bend,basis,nx,ny]

theorem mv_bend (A : Mat U K) (o x y i : U) :
    mv A (bend A o x y) i = A o x * A i y - A o y * A i x := by
  simp [mv,bend,basis,mul_sub,sum_sub_distrib,mul_comm]

omit [Fintype U] in
theorem mix_bend (A : Mat U K) (rows : U → V → K) (hx : x ∈ P) (hy : y ∈ P) :
    mix rows P (bend A o x y) =
      fun i => A o x * rows y i - A o y * rows x i := by
  funext i
  simp [mix,bend,basis,sub_mul,sum_sub_distrib,hx,hy]

theorem leaf_cof (a : Alt A) (ho : o ∈ P) (hy : y ∈ P) (hi : i ∈ P)
    (io : i ≠ o) (iy : i ≠ y) (edge : Edge A o y)
    (only : ∀ j ∈ P, Edge A y j → j = o) :
    cof A P i ≠ 0 ↔ Reg A ((P \ {o,y}).erase i) := by
  rw [cof_ne a,and_iff_right hi,reg_leaf a (mem_erase.mpr ⟨iy.symm,hy⟩)
    (mem_erase.mpr ⟨io.symm,ho⟩) (a.flip edge)
    (fun j hj e => only j (mem_erase.mp hj).2 e)]
  rw [show P.erase i \ {y,o} = (P \ {o,y}).erase i from by ext; grind]

namespace Records
variable {R : Records U K}

omit [Fintype U] in
theorem Group.no_inside (h : R.Group t P) (hy : R.g y = t)
    (_go : R.g o = R.D-t) (j : U) (hj : j ∈ insert o P) (e : Edge R.A y j) :
    j = o := by
  rcases mem_insert.mp hj with rfl|hP
  · rfl
  have z := h.low hP
  have := R.contact e
  omega

theorem Gold.turn (h : R.Gold t x y P) (go : R.g o = R.D-t)
    (edge : Edge R.A o x ∨ Edge R.A o y) :
    Ray (cof R.A (insert o P)) (bend R.A o x y) := by
  have high := h.high
  have gx := h.xlevel
  have gy := h.ylevel
  have xo : x ≠ o := by intro e; rw [e] at gx; omega
  have yo : y ≠ o := by intro e; rw [e] at gy; omega
  have hx : x ∈ insert o P := mem_insert_of_mem h.left
  have hy : y ∈ insert o P := mem_insert_of_mem h.right
  have active : ∃ j, cof R.A (insert o P) j ≠ 0 := by
    rcases edge with ex|ey
    · refine ⟨y,(leaf_cof R.alt (mem_insert_self ..) hx hy yo h.ne.symm ex
        (h.group.no_inside gx go)).mpr ?_⟩
      have ho : o ∉ P := fun e => by have := h.group.low e; omega
      rw [show ((insert o P \ {o,x}).erase y) = P \ {x,y} from by ext; grind]
      exact h.reg
    · refine ⟨x,(leaf_cof R.alt (mem_insert_self ..) hy hx xo h.ne ey
        (h.group.no_inside gy go)).mpr ?_⟩
      have ho : o ∉ P := fun e => by have := h.group.low e; omega
      rw [show ((insert o P \ {o,y}).erase x) = P \ {x,y} from by ext; grind]
      exact h.reg
  obtain ⟨j,hj⟩ := active
  refine null_ray R.alt hj ⟨bend_supported hx hy,?_⟩ ?_
  · intro i hi
    rw [mv_bend]
    rcases mem_insert.mp hi with rfl|hi
    · ring
    have low := h.group.low hi
    rw [R.zero (i := i) (j := y) (by omega), R.zero (i := i) (j := x) (by omega)]
    ring
  · rcases edge with ex|ey
    · exact ⟨y,by rw [bend_right h.ne]; exact ex⟩
    exact ⟨x,by rw [bend_left h.ne,neg_ne_zero]; exact ey⟩

theorem Gold.direction (h : R.Gold t x y P) (go : R.g o = R.D-t)
    (edge : Edge R.A o x ∨ Edge R.A o y) (rows : U → V → K) :
    Ray (mix rows (insert o P) (cof R.A (insert o P)))
        (fun i => R.A o x * rows y i - R.A o y * rows x i) := by
  have z := (h.turn go edge).mix rows (insert o P)
  rw [mix_bend _ _ (mem_insert_of_mem h.left) (mem_insert_of_mem h.right)] at z
  exact z

end Records
end
end FastLDMI.Blocking
