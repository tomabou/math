import NR53.DelayedChain

/-! An untouched coordinate cannot give a two-axis direction in any trace. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs.Delayed
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}

variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}

variable {P : I → Prop} {N : Table F H I} {G : Posted F I} {τ : I → ℕ}
  {B : Set I}
variable {u v w : Desk F H I} {r : ℕ}

def SilentAt (M : Table F H I) (i : I) := ∀ k, (M k).entry i = 0

theorem SilentAt.merge_at {d : I → Prop} (b : SilentAt M i) : SilentAt (merge M a d) i := by
  intro k
  rw [merge];split
  · exact b _
  · exact b _

theorem Chain.silent_at (d : Chain R A P (Desk.init R) v r) (c : D.c i = 0)
    (z : ∀ j, v.L.used j → (D.B *ᵥ v.L.v j) i = 0) :
    SilentAt v.M i ∧ (v.L.used i → v.L.v i = axis F i) := by
  induction d with
  | nil => exact ⟨fun _ => rfl,fun h => False.elim h⟩
  | @step u v t e l ih =>
    have g : ∀ j, u.L.used j → (D.B *ᵥ u.L.v j) i = 0 := by
      intro j b
      have h := z j (l.used _ b)
      cases l with
      | wake | rise => exact h
      | issue _ _ f _ _ =>
        exact (congrArg (fun x => (D.B *ᵥ x) i) (Posted.same _ f b)).symm.trans h
    obtain ⟨p,h⟩ := ih g
    cases l with
    | @wake k t x _ _ _ f =>
      refine ⟨fun a => ?_,h⟩
      simp only [Desk.wakeAt,Delayed.wake]
      split
      · rcases f.issued with ⟨_,rfl⟩|⟨j,b,_,rfl⟩
        · exact c
        · exact g j b
      · exact p _
    | rise => exact ⟨p.merge_at,h⟩
    | @issue k a _ _ f _ _ =>
      refine ⟨?_,?_⟩
      · simp only [Desk.addAt,finish]
        split
        · exact p.merge_at
        · exact p
      · change i = k ∨ u.L.used i → (u.L.add k (R.ray u.M k)).v i = axis F i
        rintro (rfl|b)
        · rw [Posted.fresh,ray,Cell.fix,p _];simp
        · exact (Posted.same _ f b).trans (h b)

end NR53.Skew.Hubs.Delayed
