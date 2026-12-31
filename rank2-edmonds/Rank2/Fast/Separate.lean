import Rank2.Fast.Active

/-! Separation in time quasilinear in the row count times the number
of columns, with no factor for scanning the full alphabet. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
namespace Rows
open Code
variable [DecidableEq K] {z : Fin d → K} {A : Fin u → Fin v → K}
    {s : Fin u → K} {x : Fin v → K} {y : K} {q : Avoid d u 1}

theorem loop_ok (hq : Avoids q w P) (hz : Stage.Alphabet g b z)
    (ha : ∀ i j, height g (A i j) ≤ h) {l : List (Fin v)} (hl : l.Nodup)
    (hs : Stage.Bounded g t (totals A x)) (hc : Alive z A x l)
    (ht : t+l.length*(h+b+5) ≤ slack h b v) :
    ∃ x', Meets ((Code.loop (advance q) l).run (height g) ((z,A),x,totals A x))
      ((z,A),x',totals A x') (l.length*(24*u+w+2)) (loopH P b h u v) ∧ Alive z A x' [] := by
  induction l generalizing x t with
  | nil => exact ⟨x,⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,hc⟩
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.length_cons,Nat.succ_mul] at ht
    obtain ⟨y,hy,hb,hy'⟩ := advance_ok hq hz ha hs hc hl.1 (by omega)
    obtain ⟨r,hr,hr'⟩ := ih hl.2 hb hy' (by omega)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ⟨_,(seq_meets hy hr).weaken le_rfl (by omega),hr'⟩

def zeros (d u v : ℕ) : Code (Input d u v) (State d u v) :=
  .pair .arg (.pair (.tab fun _ => .lit false) (.tab fun _ => .lit false))

def init (q : Avoid d u 1) (v : ℕ) : Separate d u v :=
  (zeros d u v).seq ((Code.loop (advance q) (List.finRange v)).seq (.seq .snd .fst))

def work (u v w : ℕ) := v*3+u*3+v*(24*u+w+2)

theorem init_ok (hq : Avoids q w P) (v : ℕ)
    (hb : ∀ b h, 2+loopH P b h u v ≤ Q.eval (b+u+v+h)) :
    Separates (init q v) (work u v w) Q := by
  intro K _ _ g b h z A hz ha
  let x : Fin v → K := fun _ => 0
  have hs : totals A x = fun _ => 0 := by funext i; simp [totals,x]
  have hc : Alive z A x (List.finRange v) := by simp [Alive,x]
  have ht : Stage.Bounded g 2 (totals A x) := by rw [hs]; exact fun _ => height_zero _
  obtain ⟨y,hy,hc'⟩ := loop_ok hq hz ha (List.nodup_finRange v) ht hc
    (by simp [slack])
  rw [List.length_finRange] at hy
  let X : Input d u v K := (z,A)
  have h₀ : Meets ((Code.arg : Code (Input d u v) _).run (height g) X) (z,A) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ (n : ℕ) : Meets ((.tab fun _ => .lit false : Code (Input d u v) (Point n)).run
      (height g) X) (fun _ => 0) (n*3) 2 := by
    have he := Code.tab_meets (fun _ : Fin n => (Cell.zero g (A := Input d u v) X).1)
    rw [Fintype.card_fin] at he
    exact he
  have h₂ := pair_meets h₀ (pair_meets (h₁ v) (h₁ u))
  have h₃ : Meets ((.seq .snd .fst : Code (State d u v) _).run
      (height g) ((z,A),y,totals A y)) y 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hu : Meets ((zeros d u v).run (height g) X) ((z,A),x,totals A x) (v*3+u*3) 2 := by
    rw [hs]; exact h₂.weaken (by omega) (by omega)
  exact ⟨y,(seq_meets hu (seq_meets hy h₃)).weaken (by unfold work; omega)
    (le_trans (by omega) (hb b h)),fun j => hc'.2.1 j (by simp),
    fun i ⟨j,hj⟩ => hc'.2.2 i ⟨j,by simp,hj⟩⟩

theorem row_bits (P : ℕ[X]) :
    ∃ Q : ℕ[X], ∀ u v b h, 2+loopH P b h u v ≤ Q.eval (b+u+v+h) := by
  let H : ℕ[X] := C 2+X*(X+X+C 5)
  refine ⟨C 2+(P.comp (X+X+H)+H),fun u v b h => ?_⟩
  simp only [eval_add, eval_C,eval_comp,eval_X]
  have hs : slack h b v ≤ H.eval (b+u+v+h) := by
    simp only [slack,H,eval_add,eval_C,eval_X,eval_mul]
    gcongr <;> omega
  exact Nat.add_le_add_left (Nat.add_le_add (eval_mono P (by omega)) hs) _

end Rows
end Rank2.Fast

