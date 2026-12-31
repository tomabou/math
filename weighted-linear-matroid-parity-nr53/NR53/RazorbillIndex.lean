import NR53.WideLabSeed

/-! The cells of the compressed input give lower bounds on stack indices. This property is available both for an empty input and after a rebuild. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
open Finset Phys.Uncut Branched.Refill.Fast Branched.Refill.Fast.Frozen
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k r n m z u ℓ t : ℕ} {b : Bank F} {s : Seed F} {P : Mem (Pile F)}

def lower (b : Bank F) (i k : ℕ) := (atCell b k i).1.2.1.1

structure Primitive (s : Seed F) (n : ℕ) (P : Mem (Pile F)) : Prop extends Old s n P where
  area : s.1.1.1.1*(s.1.1.1.2+1) ≤ capacity s
  cell : ∀ i < n, ∀ j < (P i).2.1,
    i < s.1.1.1.1 ∧ lower s.1.1 i s.1.1.1.2 = (P i).2.1 ∧
      which s.1.1 i j < s.1.1.1.2 ∧ lower s.1.1 i (which s.1.1 i j) ≤ j

theorem Primitive.of_projected {x : Branched.Refill.File F} {v : Ranges}
    (g : Good x v) (n : ℕ) :
    Primitive (projected (cache x v)) n (fun i => thinPile (x.towers i)) := by
  refine ⟨projected_old g n,Nat.le_add_right _ _,?_⟩
  intro i hi j hj
  have e : i < x.width := by
    by_contra f
    rw [Branched.Refill.File.towers,tab_out _ _ (le_of_not_gt f)] at hj
    exact Nat.not_lt_zero j hj
  let a := cache x v
  have hh : (thinPile (x.towers i)).2.1 = Branched.Refill.Fast.depth x i x.count := by
    rw [Branched.Refill.File.towers,tab_in _ _ e,Branched.Refill.File.line,tab_in _ _ e]
    rfl
  rw [hh] at hj
  obtain ⟨r,l,_⟩ := g.owner e hj
  have state_at (k : ℕ) (h : k ≤ v.1.1) :
      lower (locked a) i k = Branched.Refill.Fast.depth x i (Postorder.Split.cut v.1 k) := by
    rw [lower,read_node a h e]
    exact congrArg (fun v : Branched.Refill.Fast.Info F => v.2.1.1) (g.sample_at e h)
  have y : locked a = bank a := stable_bank a le_rfl
  change i < x.width ∧ lower (bank a) i v.1.1 = _ ∧
    which (bank a) i j < v.1.1 ∧ lower (bank a) i (which (bank a) i j) ≤ j
  rw [← y,which_eq a e,state_at _ le_rfl,g.partition.last,hh]
  rw [state_at _ (show Branched.Refill.Fast.locate a.2 a.1.1.2.1.1 i j ≤ v.1.1 from r.le)]
  exact ⟨e,rfl,r,l⟩

/-! Except at the first offset of a segment, the predecessor pin is the segment pin. Nonzero coefficients can appear only at its recorded offset. -/
def mixed (b : Bank F) (i k : ℕ) :=
  let t := atCell b k i
  lower b i k + (t.2.2.2.1 - t.2.2.1)

def Special (b : Bank F) (i j : ℕ) :=
  ∃ k ≤ b.1.2, j = lower b i k ∨ j+1 = lower b i k ∨ j = mixed b i k

theorem same_segment (d : ¬Special b i j) : which b i (j+1) = which b i j := by
  have h : testAt b i (j+1) = testAt b i j := by
    funext k
    by_cases r : k < b.1.2
    · simp only [testAt,decide_eq_true r,↓reduceIte]
      apply decide_eq_decide.mpr
      have p : j+1 ≠ lower b i (k+1) :=
        fun a => d ⟨k+1,r,.inr (.inl a)⟩
      unfold lower at p
      omega
    simp [testAt,r]
  rw [which,h,which]

theorem initial_pin (v : Mem (Data F)) (a : k < b.1.2) (h : lower b i k < j) :
    (fetch v b i j k).2.1 = (atCell b k i).2.1 := by
  have t : (atCell b k i).2.2.1 < Frozen.origin b i j k :=
    Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt h)
  simp only [fetch,ite_eq_left a,Frozen.record,Frozen.prior,ite_eq_left t,Branched.Refill.Fast.jump]

theorem empty_coeff (v : Mem (Data F)) (a : k < b.1.2) (h : lower b i k ≤ j)
    (d : j ≠ mixed b i k) : (fetch v b i j k).2.2.1 = 0 := by
  have t : (atCell b k i).2.2.2.1 ≠ Frozen.origin b i j k := by
    intro g
    apply d
    unfold Frozen.origin at g
    unfold mixed lower
    dsimp only
    rw [g,Nat.add_sub_cancel_left]
    exact (Nat.add_sub_of_le h).symm
  simp only [fetch,ite_eq_left a,Frozen.record,Frozen.coeff,ite_eq_right t]

/-! Successive stack cells have identical pins and the lower cell has zero shear away from the three published offsets. -/
theorem Primitive.ordinary (a : Primitive s n P) (hi : i < n) (hj : j < (P i).2.1)
    (e : ¬Special s.1.1 i j) :
    j+1 < (P i).2.1 ∧ ((P i).2.2 j).2.1 = ((P i).2.2 (j+1)).2.1 ∧
    ((P i).2.2 j).2.2.1 = 0 := by
  obtain ⟨iw,ht,y,l⟩ := a.cell i hi j hj
  have u : j+1 < (P i).2.1 :=
    lt_of_le_of_ne hj (fun q => e ⟨_,le_rfl,.inr (.inl (q.trans ht.symm))⟩)
  have h := lt_of_le_of_ne l (fun q => e ⟨_,y.le,.inl q.symm⟩)
  have d : j ≠ mixed s.1.1 i (which s.1.1 i j) := fun q => e ⟨_,y.le,.inr (.inr q)⟩
  refine ⟨u,?_⟩
  rw [← a.reads i hi,← a.reads i hi]
  simp only [recordAt,Frozen.stack,ite_eq_left iw,Frozen.full,Frozen.lookup,
    same_segment e,initial_pin _ y h,initial_pin _ y (Nat.lt_succ_of_lt h),
    empty_coeff _ y l d,and_self]

end NR53.Front.Archive.Wide
