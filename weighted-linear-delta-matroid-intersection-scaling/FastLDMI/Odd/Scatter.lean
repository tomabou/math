import FastLDMI.Odd.Defect
import FastLDMI.MM.Compact

/-!
# Reindexing a bordered problem

Both recursive calls use compact tables. The scatter matrix restores
all solutions in one rectangular multiplication. There is no lookup
through a linked list for each solution entry.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {g : Fin r → Fin d} {v : Fin r → K}

def embedding (g : Fin r → Fin d) : Rect K r d :=
  of fun j i => if g j = i then 1 else 0

def scatter (g : Fin r → Fin d) (v : Fin r → K) := v ᵥ* embedding g

def pick (g : Fin r → Fin d) (J : Finset (Fin d)) :=
  univ.filter fun i => g i ∈ J

omit [Field K] in
theorem pick_mem {u : Fin r} : u ∈ pick g J ↔ g u ∈ J := by simp [pick]

omit [Field K] in
theorem pick_mono (g : Fin r → Fin d) (s : J ⊆ R) : pick g J ⊆ pick g R :=
  fun _ h => pick_mem.mpr (s (pick_mem.mp h))

theorem scatter_at (c : Function.Injective g) (v : Fin r → K) (i : Fin r) :
    scatter g v (g i) = v i := by
  simp [scatter,vecMul,dotProduct,embedding,c.eq_iff]

theorem scatter_off (c : Chosen D g) (v : Fin r → K) (i : Fin d) (h : i ∉ mask D) :
    scatter g v i = 0 := by
  have n (j : Fin r) : g j ≠ i := fun e => h ((c.range _).mpr ⟨j,e⟩)
  simp [scatter,vecMul,dotProduct,embedding,n]

theorem extended (c : Chosen D g) (s : J ⊆ mask D) (h : Supp J z) :
    scatter g (z ∘ g) = z := by
  ext i
  by_cases e : i ∈ mask D
  · obtain ⟨j,rfl⟩ := (c.range _).mp e
    rw [scatter_at c.injective]
    rfl
  · rw [scatter_off c _ _ e,h i (fun a => e (s a))]

theorem scatter_support (c : Chosen D g) (h : Supp (pick g J) v) :
    Supp J (scatter g v) := by
  intro i e
  by_cases b : i ∈ mask D
  · obtain ⟨j,rfl⟩ := (c.range _).mp b
    rw [scatter_at c.injective,h _ (mt pick_mem.mp e)]
  · exact scatter_off c _ _ b

theorem scatter_dot (g : Fin r → Fin d) (v : Fin r → K) (f : Fin d → K) :
    f ⬝ᵥ scatter g v = (f ∘ g) ⬝ᵥ v := by
  rw [dotProduct_comm,scatter,← dotProduct_mulVec,dotProduct_comm]
  have u : embedding g *ᵥ f = f ∘ g := by
    ext i; simp [embedding,mulVec,dotProduct]
  rw [u]

theorem scatter_mv (g : Fin r → Fin d) (v : Fin r → K) (A : Sq K d) (i : Fin r) :
    (A *ᵥ scatter g v) (g i) = (A.submatrix g g *ᵥ v) i :=
  scatter_dot g v (A (g i))

theorem take_border (c : Chosen D g) (s : J ⊆ mask D) (h : Border A J f z a) :
    Border (A.submatrix g g) (pick g J) (f ∘ g) (z ∘ g) a := by
  refine ⟨fun i t => h.supp _ (mt pick_mem.mpr t),fun i t => ?_,?_⟩
  · rw [← scatter_mv,extended c s h.supp]
    exact h.eq _ (pick_mem.mp t)
  · rw [← scatter_dot,extended c s h.supp]
    exact h.last

theorem lift_border (c : Chosen D g) (s : J ⊆ mask D)
    (h : Border (A.submatrix g g) (pick g J) (f ∘ g) v a) :
    Border A J f (scatter g v) a := by
  refine ⟨scatter_support c h.supp,fun i t => ?_,?_⟩
  · obtain ⟨j,rfl⟩ := (c.range _).mp (s t)
    rw [scatter_mv]
    exact h.eq _ (pick_mem.mpr t)
  · rw [scatter_dot]
    exact h.last

theorem scatter_nonzero (c : Chosen D g) (h : v ≠ 0 ∨ a ≠ 0) :
    scatter g v ≠ 0 ∨ a ≠ 0 := by
  refine h.imp (fun n e => n ?_) id
  ext i
  rw [← scatter_at c.injective v i,e]
  rfl

theorem take_line (c : Chosen D g) (s : J ⊆ mask D) (h : BorderedLine A J f) :
    BorderedLine (A.submatrix g g) (pick g J) (f ∘ g) := by
  obtain ⟨z,a,e,n,t⟩ := h
  refine ⟨_,_,take_border c s e,?_,fun w b j => ?_⟩
  · refine n.imp (fun u h => u ?_) id
    have y := extended c s e.supp
    rw [h,scatter,zero_vecMul] at y
    exact y.symm
  · obtain ⟨u,r,q⟩ := t _ _ (lift_border c s j)
    refine ⟨u,funext fun i => ?_,q⟩
    rw [← scatter_at c.injective w i,r]
    rfl

end
end FastLDMI.Odd
