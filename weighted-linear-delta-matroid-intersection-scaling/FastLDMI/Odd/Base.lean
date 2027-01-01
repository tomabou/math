import FastLDMI.Odd.Scatter
import FastLDMI.MM.Main

/-!
# Reading the one-dimensional solution at a terminal node

The first component is the border scalar. Rows for indices outside
the prescribed support are replaced by unit rows. An omitted column
of the rank profile yields a nonzero column of the kernel projector.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}

def system (A : Sq K d) (D : Flags d) (f : Fin d → K) : Sq K (d+1) :=
  of (Fin.cases (Fin.cases 0 f) fun i =>
    if D i then Fin.cases (f i) (A i) else Fin.cases 0 (Star.unitVec K i))

def tail (x : Fin (d+1) → K) : Fin d → K := x ∘ Fin.succ

theorem system_first (A : Sq K d) (D : Flags d) (f : Fin d → K) (x : Fin (d+1) → K) :
    (system A D f *ᵥ x) 0 = f ⬝ᵥ tail x := by
  rw [mulVec,dotProduct,Fin.sum_univ_succ]
  simp [system,dotProduct,tail]

theorem system_last (A : Sq K d) (D : Flags d) (f : Fin d → K) (x : Fin (d+1) → K)
    (i : Fin d) :
    (system A D f *ᵥ x) i.succ =
      if D i then (A *ᵥ tail x) i + x 0 * f i else tail x i := by
  rw [mulVec,dotProduct,Fin.sum_univ_succ]
  cases h : D i
  · simp [system,h]
    exact Star.unit_dot i (tail x)
  · simp [system,h,mulVec,dotProduct,tail,add_comm,mul_comm]

theorem system_null (A : Sq K d) (D : Flags d) (f : Fin d → K) (x : Fin (d+1) → K) :
    system A D f *ᵥ x = 0 ↔ Border A (mask D) f (tail x) (x 0) := by
  constructor
  · intro e
    refine ⟨fun i n => ?_,fun i m => ?_,(system_first ..).symm.trans (congrFun e 0)⟩
    · rw [← ite_eq_right_iff.mpr (by
          intro t; exact (n (mem_mask.mpr t)).elim : D i → (A *ᵥ tail x) i + x 0 * f i = tail x i),
        ← system_last]
      exact congrFun e _
    · have w := congrFun e i.succ
      rwa [system_last,if_pos (mem_mask.mp m)] at w
  · intro e
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [system_first,e.last]; rfl
    · rw [system_last]
      split
      · exact e.eq _ (mem_mask.mpr (by assumption))
      · exact e.supp _ (mt mem_mask.mp (by assumption))

theorem tail_nonzero (x : Fin (d+1) → K) (h : x ≠ 0) : tail x ≠ 0 ∨ x 0 ≠ 0 := by
  by_contra! n
  apply h
  ext i
  exact Fin.cases n.2 (fun j => congrFun n.1 j) i

theorem line_system (L : BorderedLine A (mask D) f) :
    ∃ x ≠ 0, system A D f *ᵥ x = 0 := by
  obtain ⟨z,a,e,n,_⟩ := L
  let x : Fin (d+1) → K := Fin.cases a z
  have y : tail x = z := funext fun i => by simp [tail,x]
  have w : x 0 = a := by simp [x]
  refine ⟨x,?_,(system_null ..).mpr (by rw [y,w]; exact e)⟩
  intro g
  rw [g] at w y
  exact n.elim (fun t => t y.symm) (fun t => t w.symm)

variable [DecidableEq K] {rpt : Report K d d}

theorem omitted (b : ValidReport A rpt) (h : ∃ x ≠ 0, A *ᵥ x = 0) :
    ∃ i, rpt.2.1.2 i = false := by
  by_contra! u
  have all : ∀ i, diagonalBits (rpt.1*A) i = true := by
    rw [← b.colFlags]
    simpa using u
  have y := b.inv.cols.all_iff
  rw [← transpose_mul] at y
  have t : rpt.1 * A = 1 := by
    apply Matrix.transpose_injective
    rw [transpose_one]
    exact y.mp all
  obtain ⟨x,n,e⟩ := h
  have j := congrArg (rpt.1 *ᵥ ·) e
  dsimp only at j
  rw [mulVec_mulVec,t,one_mulVec,mulVec_zero] at j
  exact n j

def kernel (A B : Sq K d) (i : Fin d) (j : Fin d) :=
  (if j = i then 1 else 0) - (B*A) j i

theorem kernel_spec (b : ValidReport A rpt) (h : rpt.2.1.2 i = false) :
    kernel A rpt.1 i ≠ 0 ∧ A *ᵥ kernel A rpt.1 i = 0 := by
  constructor
  · intro u
    rw [b.colFlags] at h
    have w : (rpt.1*A) i i = 0 := by simpa [diagonalBits] using h
    simpa [kernel,w] using congrFun u i
  · have y : kernel A rpt.1 i = Star.unitVec K i - (rpt.1*A) *ᵥ Star.unitVec K i := by
      ext j
      simp [kernel,Star.unitVec,Pi.single_apply]
    rw [y,mulVec_sub,mulVec_mulVec,← Matrix.mul_assoc,b.inv.original,sub_self]

end
end FastLDMI.Odd
