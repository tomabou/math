import FastLDMI.Arms.Finish.Patch
open LDMI Finset
open scoped symmDiff

namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {A B Z : LDMI.Mat V K} {s t u N : Finset V} {x y i j : V}
    {b k G m n r : ℕ} {l q : List V} {d : Axis V}
    {g : MM.Kernels} {ε S T C D : ℝ}

/-! # Pending batch invariant and principal pivot uniqueness -/

variable {P Q : Pack V K}


omit [DecidableEq K] in
theorem unique (a : Alt A) (b : Alt B) (p : LDMI.Pivot A s B)
    (q : LDMI.Pivot A s Z) : Z = B := by
  have w : LDMI.Pivot B ∅ Z := by simpa using (p.symm a b).comp q
  funext i j
  have t : LDMI.mv Z (basis j) = LDMI.mv B (basis j) := by
    simpa using w (basis j)
  simpa using congrFun t i

structure Good (P : Pack V K) (N : Finset V) : Prop where
  base : Alt P.base
  now : Alt P.current
  pivot : LDMI.Pivot P.base P.mask P.current
  count : P.count = P.patches.length
  size : P.mask.card = 2*P.patches.length
  free : Disjoint P.mask N

structure Ready (P : Pack V K) (N : Finset V) (b : ℕ) : Prop extends Good P N where
  short : P.patches.length < b

omit [DecidableEq K]
theorem initial (a : Alt A) (N : Finset V) (p : 0 < b) :
    Ready (Pack.plain A) N b := by
  exact ⟨⟨a,a,LDMI.Pivot.nil A,rfl,rfl,by simp [Pack.plain]⟩,p⟩

theorem Ready.restrict (r : Ready P N b) (h : s ⊆ N) : Ready P s b :=
  ⟨⟨r.base,r.now,r.pivot,r.count,r.size,r.free.mono_right h⟩,r.short⟩

theorem Good.regular (r : Good P N) : Reg P.base P.mask := by
  simpa [xor_union (show Disjoint P.mask ∅ by simp)] using (r.pivot.reg r.base r.now ∅).mp (reg_empty _)

theorem Good.push (d : Axis V) (r : Good P (insert x s)) (y₁ : y ∈ s)
    (x₁ : x ∉ s) (e : Edge P.current x y) :
    Good (P.push d x y).value (s.erase y) := by
  have o : x ∉ P.mask := fun w => disjoint_left.mp r.free w (mem_insert_self _ _)
  have t : y ∉ P.mask := fun w => disjoint_left.mp r.free w (mem_insert_of_mem y₁)
  have c := r.now.ne e
  have j : P.mask ∆ ({x,y} : Finset V) = insert x (insert y P.mask) := by
    rw [xor_union]
    · ext i;simp
    exact disjoint_left.mpr (fun i w a => by
      rcases mem_insert.mp a with rfl|b
      · exact o w
      exact t (mem_singleton.mp b ▸ w))
  refine ⟨r.base,?_,?_,congrArg Nat.succ r.count,?_,?_⟩
  · rw [Pack.current_push];exact r.now.pivot _ _
  · rw [Pack.current_push]
    have w := r.pivot.comp (pivot_correct r.now e)
    rw [j] at w
    exact w
  · change (insert x (insert y P.mask)).card = 2*(P.patches.length+1)
    rw [card_insert_of_notMem (by simp [c,o]),card_insert_of_notMem t,r.size]
    omega
  change Disjoint (insert x (insert y P.mask)) (s.erase y)
  rw [disjoint_insert_left,disjoint_insert_left]
  exact ⟨fun w => x₁ (mem_erase.mp w).2,notMem_erase _ _,
    r.free.mono_right ((erase_subset _ _).trans (subset_insert _ _))⟩

end
end FastLDMI.Arms.Finish
