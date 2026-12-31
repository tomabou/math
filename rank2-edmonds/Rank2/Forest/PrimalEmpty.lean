import Rank2.Forest.PrimalInstall

/-! Empty dimensions. No lower bound on the input length in terms of
the dimensions is needed in this case. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Run Code Pencil Polynomial

variable {n p m : ℕ} {K : Type} [Field K]

def noIndex (n : ℕ) : Fin 0 ↪ Fin n :=
  ⟨Fin.elim0,fun i => Fin.elim0 i⟩

theorem named_empty (n : ℕ) : Names (fun _ => false) (noIndex n) := by
  intro i
  simp

theorem empty_realizes (full : Bool) (he : n = 0 ∨ p = 0) (a : Data n p m K) :
    Realization full a (emptyReport n p m) 0 := by
  have hr (s : Support m) : Pencil.rank a s = 0 := by
    unfold Pencil.rank fracRank
    apply Nat.eq_zero_of_le_zero
    rcases he with hi | hj
    · apply (Matrix.rank_le_card_height _).trans
      simp [hi]
    · apply (Matrix.rank_le_card_width _).trans
      simp [hj]
  have hn := (numeric_le a (Support.all m) (0 : Fin m → K)).trans (hr _).le
  have hk : Kept full a (fun _ => false) := by
    cases full
    · exact (hr _).trans (hr _).symm
    · exact (show Optimal a (fun _ => false) from ⟨(hr _).trans (hr _).symm,by simp⟩)
  unfold emptyReport
  refine ⟨⟨(hr _).symm,hk,
      noIndex n,noIndex p,named_empty n,named_empty p,?_⟩,
    Nat.eq_zero_of_le_zero hn,by simp,noIndex n,noIndex p,named_empty n,named_empty p,?_⟩
  · simp [minor]
  · simp

def emptyProc (n p m : ℕ) : Proc n p m 1 :=
  (.pair (.pair (.number 0) (.pair (.tab fun _ => .flag false)
    (.pair (.tab fun _ => .flag false) (.tab fun _ => .flag false))))
    (.tab fun _ => .lit false) : Code (Data n p m) (Tuple n p m)).seq (direct n p m 1)

variable [DecidableEq K]

theorem empty_ok (g : Gauge K) (a : Data n p m K) :
    Meets ((emptyProc n p m).run (height g) a) (emptyReport n p m,cells 1 (0 : Fin m → K))
      (20*extent n p m) 2 := by
  have hf (r : ℕ) : Meets ((.tab (fun _ => .flag false) : Code (Data n p m) (Mask r)).run
      (height g) a) (fun _ => false) (r*3) 0 := by
    have he (i : Fin r) : Meets ((.flag false : Code (Data n p m) Flag).run (height g) a)
        false 1 0 := ⟨rfl,le_rfl,le_rfl⟩
    simpa using Code.tab_meets he
  have hz (i : Fin m) : Meets ((.lit false : Code (Data n p m) Scalar).run (height g) a)
      0 1 2 := ⟨rfl,le_rfl,height_zero g⟩
  have hi : Meets ((.number 0 : Code (Data n p m) Index).run (height g) a)
      0 1 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hw := pair_meets (pair_meets hi (pair_meets (hf m) (pair_meets (hf n) (hf p))))
    (Code.tab_meets hz)
  rw [Fintype.card_fin] at hw
  exact (seq_meets hw (direct_ok g (emptyReport n p m) 0 1)).weaken
    (by unfold directW Extension.cellW matCost extent;omega) (by omega)

theorem empty_works {R : ResultLaw} (hR : R.Empty) (he : n = 0 ∨ p = 0) (P : ℕ[X]) (hp : ∀ x, 2 ≤ P.eval x) :
    R.Works (emptyProc n p m) (20*extent n p m) P := by
  constructor
  · intro K _ _ a
    have hu := empty_ok none a
    change R.Valid a ((emptyProc n p m).run (height none) a).val ∧ _
    rw [hu.1]
    exact ⟨identity_valid (hR he a) Nat.one_pos,hu.2.1⟩
  · intro a
    have hu := empty_ok rational a
    change R.Valid a ((emptyProc n p m).run (height rational) a).val ∧ _
    rw [hu.1]
    exact ⟨identity_valid (hR he a) Nat.one_pos,hu.2.1,hu.2.2.trans (hp _)⟩

end Rank2.Primal

