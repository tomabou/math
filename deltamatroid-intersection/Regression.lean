import Delta

/-!
Regression lemmas for the public semantics. They are checked separately,
and no theorem in Delta imports this file.
-/
namespace Delta.Regression
open Finset Matrix Polynomial Sum
open scoped symmDiff
noncomputable section

variable {F : Type*} [Field F] {t u : ℕ}

-- An empty feasible answer has its own tag and constant cost.
example [DecidableEq F] (M : Machine Empty t u) (I : Input Empty F) (x) :
    M.run I x = ⟨some ∅,1⟩ := M.empty I x (by simp)

-- The same source program has a short zero-denominator path.
def probe : Code Unit Bool :=
  .calc .div .one (.input ()) (.test (.slot 0) (.stop true) (.stop false))

example : probe.run (fun _ => (0 : ZMod 3)) = ⟨true,6⟩ := by rfl
example [DecidableEq F] (v : F) (hv : v ≠ 0) :
    probe.run (fun _ => v) = ⟨false,7⟩ := by
  simp [probe,Code.run,Code.exec,Code.evalWith,Op.step,Source.check_eq,Source.fetch,
    Timed.tick,Timed.bind,Timed.ret,Source.get,pushed,hv]

private theorem zero_minor {E : Type} [DecidableEq E] (U : Finset E) :
    (principal (0 : Matrix E E F) U).det ≠ 0 ↔ U = ∅ := by
  by_cases h : U = ∅
  · subst U; simp [det_isEmpty]
  · have _ : Nonempty U := Finset.nonempty_coe_sort.mpr (Finset.ne_empty_iff_nonempty.mp h)
    change (0 : Matrix U U F).det ≠ 0 ↔ _
    simp [det_zero,h]

def zeros (F : Type*) [Field F] (s t : Finset Unit) (w : ℤ) : Input Unit F :=
  ⟨0,0,s,t,fun _ => w,by simp,by simp⟩

private theorem zeros_feas (s t : Finset Unit) (w : ℤ) (Z : Finset Unit) :
    (zeros F s t w).Feas Z ↔ Z = s ∧ Z = t := by
  change (principal (0 : Matrix Unit Unit F) (Z ∆ s)).det ≠ 0 ∧
    (principal (0 : Matrix Unit Unit F) (Z ∆ t)).det ≠ 0 ↔ _
  rw [zero_minor,zero_minor,Finset.symmDiff_eq_empty,Finset.symmDiff_eq_empty]

-- With one twist there is no solution, on every label.
example (α : Unit → F) (o : Reply Unit) (h : (zeros F ∅ univ 1).TrialOK α o) :
    o = none := by
  apply (impossible _ h.sound).1
  rintro ⟨Z,hz⟩
  obtain ⟨rfl,e⟩ := (zeros_feas _ _ _ _).mp hz
  exact (Finset.univ_nonempty.ne_empty e.symm).elim

-- With two twists and a negative weight, the only solution scores -3.
example : (zeros F univ univ (-3)).Optimal univ ∧
    (zeros F univ univ (-3)).score univ = -3 ∧
    (Accounting.prefer (zeros F univ univ (-3)).w none (some univ)).value = some univ := by
  refine ⟨⟨(zeros_feas _ _ _ _).mpr ⟨rfl,rfl⟩,?_⟩,by simp [Input.score,zeros],rfl⟩
  intro Z hz
  rw [((zeros_feas _ _ _ _).mp hz).1]

-- Characteristic two permits a nonzero diagonal and an odd solution.
def diagonalTwo : Input Unit (ZMod 2) where
  A := 1
  B := 0
  S := ∅
  T := univ
  w := fun _ => 1
  skewA := by
    ext i j
    simp [show -(1 : ZMod 2) = 1 by decide]
  skewB := by simp

example (Z : Finset Unit) : diagonalTwo.Feas Z ↔ Z = univ := by
  change (principal (1 : Matrix Unit Unit (ZMod 2)) (Z ∆ ∅)).det ≠ 0 ∧
    (principal (0 : Matrix Unit Unit (ZMod 2)) (Z ∆ univ)).det ≠ 0 ↔ _
  rw [zero_minor,Finset.symmDiff_eq_empty,principal,Matrix.submatrix_one _ Subtype.val_injective]
  simp

-- A bad label can fail even though the empty set is feasible.
private theorem zeros_root (α : Unit → F) :
    (zeros F ∅ ∅ 1).D α star = X^2 * C (α ())^2 := by
  unfold Input.D
  rw [det_mask_pair _ (i := inl ()) (j := inr ()) (by simp) 1
    (by rintro (⟨⟩|⟨⟩) hi hj k <;> contradiction), one_pow,mul_one]
  simp [Input.global,pick_star,Input.high,Input.lowRows,Input.decode,Input.negSet,zeros,
    Input.rho,Input.mono,side,mate,cross]
  ring

-- The same certified program fails on label 0 and returns the feasible
-- empty set on label 1. Failure is not a certificate of infeasibility.
example [DecidableEq F] :
    let I := zeros F ∅ ∅ 1
    ∃ p : TrialProgram Unit, I.Feas ∅ ∧
      (runTrial p I 0).value = none ∧ (runTrial p I 1).value = some ∅ := by
  intro I
  obtain ⟨p,hp⟩ := fixed_label_program Unit F I.size
    (ω := 3) (C := 17) (by norm_num) (by norm_num) (cubic_program F)
  have h (a : Unit → F) : I.TrialOK a (runTrial p I a).value := by
    simpa only [Input.TrialOK,Input.ψ,Input.attachedDet_eq] using (hp I le_rfl a).1
  refine ⟨p,(zeros_feas _ _ _ _).mpr ⟨rfl,rfl⟩,(h 0).1.mpr ?_,?_⟩
  · simp [I,zeros_root]
  · cases e : (runTrial p I 1).value with
    | none =>
      have bad := (h 1).1.mp e
      simp [I,zeros_root] at bad
    | some Z =>
      have f := (h 1).sound _ e
      rw [((zeros_feas _ _ _ _).mp f).1]

-- Both private witnesses are kept. Here one side needs its only private
-- index and the other side has no private indices. The public score is -3.
def projected (F : Type*) [Field F] : Projection.Instance Unit Unit Empty F where
  A := 0
  B := 0
  S := (univ : Finset Unit).disjSum univ
  T := (univ : Finset Unit).disjSum ∅
  w := fun _ => -3
  skewA := by simp
  skewB := by simp

example [DecidableEq F] (c : Projection.Minus F) :
    let P := projected F
    let W := Projection.merge (univ : Finset Unit) (univ : Finset Unit)
      (∅ : Finset Empty) ∅
    (P.reduce c).Feas W ∧ (P.reduce c).score W = -3 := by
  intro P W
  have hf : P.Feas univ univ ∅ := by
    simp [Projection.Instance.Feas, P, projected, zero_minor]
  have h := P.lift c hf
  have hh : Projection.bit (Projection.oddBit
      ((univ : Finset Unit).card + (univ : Finset Unit).card + (∅ : Finset Empty).card)) = ∅ := by
    simp [Projection.bit,Projection.oddBit]
  rw [hh] at h
  refine ⟨h,?_⟩
  rw [P.reduce_score]
  simp only [W,Projection.merge,toLeft_disjSum]
  simp [P,Projection.Instance.score,projected]

-- A characteristic-two filler accepts odd cardinality.
example (c : Projection.Minus (ZMod 2)) :
    (principal (Projection.pad (I := Unit) c) univ).det ≠ 0 :=
  Projection.pad_regular c _ (fun h => (h (by decide)).elim)

end
end Delta.Regression
