import NR53.AlarmShape
import NR53.AlarmBuildCost

/-! The setup allowance is linear in both dimensions, times a shared logarithm. No square padding factor enters. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}

section
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
variable {Q V : Bool → ℕ → ℤ} {B : Grid F}
variable {q : ℕ × ℕ} {v : ℤ} {V' : Axis}
variable {E : ℤ} {Y : Twin (Mem ℤ)} {p₀ : Mem ℤ}

def setupTime (m n : ℕ) := 2*(m+n+2)*overhead m n

theorem span_setup : 2*(m+n+2) ≤ setupTime m n :=
  Nat.le_mul_of_pos_right _ overhead_one

theorem enough_setup : 1 ≤ setupTime m n := by
  have := span_setup (m:=m) (n:=n)
  omega

theorem log_setup : overhead m n ≤ setupTime m n :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem extra_setup (e : i ≤ m+n) : extra i ≤ setupTime m n := by
  have a := overhead_bound (k:=i) (m:=m) (n:=n) (by omega)
  exact (show extra i ≤ overhead m n by unfold extra;omega).trans log_setup

theorem sources_le : sources (design m n E) b ≤ m+n := by
  cases b
  · exact Nat.le_add_left n m
  · exact Nat.le_add_right m n

theorem width_setup : width (design m n E) b * (depth (design m n E) b+1) ≤
    setupTime m n := by
  apply Nat.mul_le_mul
  · exact (small_design b).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right sources_le _))
  · exact_mod_cast (fits_design (m:=m) (n:=n) (E:=E) b).1

end

/-! The setup code computes the complete plan and banks from the two initial price vectors. Starting from rest lets the very first activations obey the same accounting as later ones. -/
section
variable {x : I → X} {z₁ : X → Tree} {q₁ : X → ℕ × ℕ} {u₁ : X → Tag} {h₁ : X → Panel} {t₁ d₁ j₁ i₁ : X → ℕ} {p₁ b₁ e₁ y₁ : X → ℤ} {f : X → Bool}
variable {f₁ : X → Lane} {m₁ w₁ : X → ℕ} {g₁ : X → Mem ℕ}
variable {a₁ : X → Twin (Mem ℤ)} {v₁ : X → Mem ℤ} {u : X → Plan} {Q₁ : X → Clocks}

abbrev Initial := (ℕ × ℕ × ℕ) × Twin (Mem ℤ)

def boot (a : Initial) := launch a.1.1 a.1.2.1 a.1.2.2 a.2

theorem boot_paid (F : Type) [Field F] [DecidableEq F] (a : I → Initial) :
    Paid F a (fun i => boot (a i))
      (fun i => setupTime (a i).1.1 (a i).1.2.1) := by
  have p := Fixed.var (F:=F) (X:=Initial)
  unfold boot
  refine launch_paid p.snd p.fst.fst p.fst.snd.fst p.fst.snd.snd ?_ ?_ ?_ ?_ ?_ ?_
  · intro i;dsimp only;exact_mod_cast enough_setup
  · intro i
    have s := span_setup (m:=(a i).1.1) (n:=(a i).1.2.1)
    exact_mod_cast (show (a i).1.1 ≤ setupTime (a i).1.1 (a i).1.2.1 by omega)
  · intro i
    have s := span_setup (m:=(a i).1.1) (n:=(a i).1.2.1)
    exact_mod_cast (show (a i).1.2.1 ≤ setupTime (a i).1.1 (a i).1.2.1 by omega)
  · intro i;exact_mod_cast extra_setup (Nat.le_add_left _ _)
  · intro i;exact_mod_cast extra_setup (Nat.le_add_right _ _)
  · intro i j;dsimp only [layout]
    exact_mod_cast width_setup

end

end NR53.Alarm
