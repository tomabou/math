import NR15.Flag.CacheSparse

/-! Scalar access to the source table suffices for the LF8 theorem.
No dense table of size rank times columns is prepared in a thin call. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Assembly.Cache
open NR53 Finset Numerical
variable {F X : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T U : ι → ℝ} {m n i j k l : ℕ}
    {x : Frame F} {b : Task F} {y : X}
    (f : (X × ℕ) × ℕ → F)

variable {c p : ℕ} (h : Fixed F f)
  {δ : ℝ} {g : Grid F}

theorem install_plan (a : Plan b n c p) : Plan (install b g) n c p :=
  ⟨a.xPos,a.yPos,a.xLe,a.yLe,a.pos,a.unit,a.thin,a.sources,a.legal,a.ranges,a.overlap⟩

theorem raw_plan (a : Plan (install b g) n c p) : Plan b n c p :=
  ⟨a.xPos,a.yPos,a.xLe,a.yLe,a.pos,a.unit,a.thin,a.sources,a.legal,a.ranges,a.overlap⟩

include h
theorem paid_source (d : 0 < δ) (a : ι → Task F × X) (n c p : ι → ℕ)
    (q : ∀ i, Plan (a i).1 (n i) (c i) (p i)) :
    Paid F a (fun i => source f (a i).1 (a i).2)
      (fun i => fee δ (a i).1 (n i) (c i) (p i)) := by
  let T := fun i => fee δ (a i).1 (n i) (c i) (p i)
  have t : Budget T := fun i => (q i).budget δ
  apply Paid.test (p:=fun i => narrow (a i).1) t ((Fixed.var.fst.seq fixed_narrow).paid a t)
  · let J := {i // narrow (a i).1}
    have u := paid_sparse f h (fun i : J => ((a i).1.1,(a i).2))
      (fun i => upper (a i).1 (c i) (p i)) (fun i => (q i).xPos)
      (fun i => (q i).yPos) (fun i => (q i).light)
    have v := u.mono (U:=fun i : J => T i) (fun i => (q i).short d.le i.property)
    exact ((Paid.input.fst.fst.pair Paid.input.snd).seq v).congr (fun i =>
      (ite_eq_left i.property).symm)

  · let J := {i // ¬ narrow (a i).1}
    have l (i : J) : rank (a i).1.1 ≤ rows (a i).1.1 :=
      (q i).sources.trans ((le_of_not_gt i.property).trans (min_le_right _ _))
    have b (i : J) : (rank (a i).1.1:ℝ) * cols (a i).1.1 ≤ T i := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (l i))
        (Nat.cast_nonneg _)).trans ((q i).area d.le)
    have u := paid_dense f h (a:=fun i : J => ((a i).1.1,(a i).2))
      (T:=fun i : J => T i) (fun i => t _) (fun i => (q i).xPos) b
    exact ((Paid.input.fst.fst.pair Paid.input.snd).seq u).congr (fun i =>
      (ite_eq_right i.property).symm)

theorem paid_ready (d : 0 < δ) (a : ι → Task F × X) (n c p : ι → ℕ)
    (q : ∀ i, Plan (a i).1 (n i) (c i) (p i)) :
    Paid F a (fun i => ready f (a i).1 (a i).2)
      (fun i => fee δ (a i).1 (n i) (c i) (p i)) :=
  (Paid.input.fst.pair (paid_source f h d a n c p q)).thenFixed
    (show Fixed F (fun z : Task F × Grid F => install z.1 z.2) by circuit)
    (fun i => (q i).budget δ)

end NR15.Flag.Assembly.Cache
