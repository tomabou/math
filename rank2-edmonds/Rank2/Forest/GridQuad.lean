import Rank2.Forest.GridSelect

/-! Compiled characteristic-two branch. Its projection is summarized
by a single scalar read with three matrix accesses and two additions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Extension Pencil Code Run Polynomial

variable {K : Type} [Field K] [DecidableEq K] {a₀ : K}
    {m n p w t : ℕ} {full : Bool} {P : Program n p m} {J : ℕ[X]}

abbrev Auto (n p m : ℕ) := Code (Data n p m) (Both (Response n p m) Scalar)
abbrev QuadIn (n p m : ℕ) := Both (Primal.Cell 2) (encode (Fin 2) (Query n p m))
abbrev QuadOut (n p m : ℕ) := Both (Primal.Cell 2) (encode (Fin 2) (Response n p m))
abbrev Quad (n p m : ℕ) := Code (QuadIn n p m) (QuadOut n p m)

def generator (n p m : ℕ) : Code (Data n p m) (Primal.Cell 2) :=
  .matrix fun i j => .lit (decide (i ≠ 0 ∨ j ≠ 0))

def inject (n p m : ℕ) : Code (Data n p m) (QuadIn n p m) :=
  .pair (numeral (Fin 2) true) (.pair (Primal.putData n p m 2) (generator n p m))

def raw (a : Data n p m K) : QuadIn n p m K :=
  ((1 : Sq (Fin 2) K),Primal.tabData 2 a,companion K)

def injectW (n p m : ℕ) := cellW 2 + (Primal.dataW n p m 2 + cellW 2)

theorem inject_ok (a : Data n p m K) :
    Eval (inject n p m) a (raw a) (injectW n p m) := by
  have he : Eval (numeral (Fin 2) true : Code (Data n p m) _) a
      (1 : Sq (Fin 2) K) (cellW 2) := by
    change Eval _ _ _ (cellW (Fintype.card (Fin 2)))
    apply Eval.table
    intro i
    apply Eval.table
    intro j
    simp [Eval,exec,Code.run,Run.step,Matrix.one_apply]
  have hg : Eval (generator n p m) a (companion K) (cellW 2) := by
    change Eval _ _ _ (cellW (Fintype.card (Fin 2)))
    apply Eval.table
    intro i
    apply Eval.table
    intro j
    fin_cases i <;> fin_cases j <;> exact ⟨rfl,show 1 ≤ 4 by decide⟩
  exact he.pair ((Primal.putData_eval a).pair hg)

def readout (n p m : ℕ) : Code (QuadOut n p m) (Both (Response n p m) Scalar) :=
  .pair .snd (.op .add (.get .fst 1 0) (.op .add (.get .fst 0 1) (.get .fst 1 1)))

theorem readout_ok (E : Sq (Fin 2) K) (y : Triple.Reply n p m) :
    Eval (readout n p m) (E,y) (y,selector E) 14 := by
  rw [selector_eq]; exact ⟨rfl,le_rfl⟩

def quadW (n p m t w : ℕ) := injectW n p m + ((18*t+6)*w + 14)

theorem quad {u : Kernels (Fin 2)} (hu : Extension.Ready u t)
    (hP : Works full P w J) :
    ∃ q : Auto n p m, ∀ (K : Type) [Field K] [DecidableEq K] (_ : (1:K)+1 = 0)
      (a : Data n p m K), let h := exec q a
      Canonical full a h.val.1 h.val.2 ∧ h.work ≤ quadW n p m t w := by
  obtain ⟨q,hq⟩ := compile u.mkKit P
  refine ⟨(inject n p m).seq (q.seq (readout n p m)),?_⟩
  intro K _ _ h a
  let e := exec q (raw a)
  let E : Sq (Fin 2) K := Matrix.of e.val.1
  let y : Triple.Reply n p m := e.val.2
  have hm (L : Type) [Field L] (f : K →+* L) (r : L) (hr : Root r) :
      e.work ≤ (18*t+6)*w ∧
      ((selector E = 1 ∧ Valid full (extend f a) r y) ∨
        (Third (f (selector E)) ∧ Valid full (extend f a) (f (selector E)) y)) := by
    let _ : DecidableEq L := Classical.decEq _
    let s := splitting f (basis r) (invertible r)
    let b : Fin 2 → Query n p m L := fun i => (extend f a,roots r i)
    have hL := copy_two f h
    have hq' := hq K L s _ (Kernels.correct s hu) 1 (raw a).2 b s.valid_one
      (fun i _ => ⟨Primal.tabData_rel a (split_ground f _ (invertible r)) i,
        splitting_ok f hL hr i⟩)
    have ht (i : Fin 2) : Third (roots r i) := by
      fin_cases i
      · exact hr.third
      · exact (hr.other hL).third
    have hl (i : Fin 2) (hi : s.Live E i) :
        e.work ≤ (18*t+6)*w ∧ Valid full (extend f a) (roots r i) y := by
      obtain ⟨_,hy,hw⟩ := hq'.2 i hi
      obtain ⟨hv,hr'⟩ := hP.1 L (extend f a) (roots r i) (ht i)
      have hY : y = (exec P (b i)).val := Prod.ext (Primal.record_eq hy.1) (funext hy.2)
      exact ⟨hw.trans (Nat.mul_le_mul_left _ hr'),hY.symm ▸ hv⟩
    rcases classify h hr hq'.1 with ⟨he,hall⟩|⟨_,i,hi,hf⟩
    · exact ⟨(hl 0 (hall 0)).1,Or.inl ⟨he,(hl 0 (hall 0)).2⟩⟩
    · refine ⟨(hl i hi).1,Or.inr ?_⟩
      change f (selector E) = roots r i at hf
      rw [hf]
      exact ⟨ht i,(hl i hi).2⟩
  obtain ⟨r,hr⟩ := root_exists (AlgebraicClosure K)
  have hw := (hm _ (algebraMap K _) r hr).1
  have hf : Eval q (raw a) (E,y) ((18*t+6)*w) := ⟨rfl,hw⟩
  have hu' := (inject_ok a).seq (hf.seq (readout_ok E y))
  dsimp only
  rw [hu'.1]
  exact ⟨canonical_of_splits h (fun L _ f z hz => (hm L f z hz).2),hu'.2⟩

end Rank2.Triple
