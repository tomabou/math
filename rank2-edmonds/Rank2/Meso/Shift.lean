import Rank2.Forest.Window
import Rank2.Stage

/-! Strips for a simultaneous movement and a rank-change test at the same cost. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer

variable {d n p m s h w : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {σ : Fin s ↪ Fin m}
abbrev Input (m n p s : ℕ) := Both (Point s)
    (Both (Mat (Fin n) (Line s)) (Both (Mat (Line m) (Line s))
      (Mat (Line s) (Fin p))))
abbrev Output (m n s : ℕ) := Both Flag (Both (Mat (Fin n) (Line s)) (Mat (Line m) (Line s)))

def Shifts (σ : Fin s ↪ Fin m) (q : Code (Input m n p s) (Output m n s)) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
    (α : Fin s → K) (L : Matrix (Fin n) (Line s) K) (E : Matrix (Line m) (Line s) K)
    (R : Matrix (Line s) (Fin p) K) (T : Mid s K),
    Stage.Bounded g h α → Small g h L → Small g h E → Small g h R →
    Resolves (E.submatrix (Bundle.atLine σ) id) (scales α) T →
    ∃ f : Bool, (f = true ↔ L*T*R ≠ 0) ∧
      Meets (q.run (height g) (α,L,E,R)) (f,L*T,E*T) w (P.eval (h+m)) ∧
      Small g (P.eval (h+m)) (L*T) ∧ Small g (P.eval (h+m)) (E*T)

def ShiftSpeed (ε : ℝ) :=
  ∃ D : ℝ, ∃ P : ℕ[X], 0 < D ∧ ∀ m n p s, n ≤ 4*width m → p ≤ 4*width m →
    ∀ σ : Fin s ↪ Fin m, ∃ q w, Shifts (p := p) (n := n) σ q w P ∧
      (w : ℝ) ≤ D*(width m:ℝ)*(width s:ℝ)^(5/4+ε)

open Forest.Circuit

omit [DecidableEq K] in
theorem strip_resolves {C S : Mid m K} {x y : Fin m → K}
    (hs : Resolves C (scales (y-x)) S)
    (hw : ∀ i, i ∉ Set.range σ → x i = y i) :
    ∃ T : Mid s K, Resolves (Bundle.subB σ C) (scales ((y-x) ∘ σ)) T ∧
      Palette.insert σ T = S := by
  have hk : Bundle.extend σ ((y-x) ∘ σ) = y-x :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (Palette.patch_again hw))
  have hr := hs.regular
  rw [←hk] at hr
  have ht := of_regular ((Bundle.regular_iff _ _ _).mp hr)
  have he := Palette.insert_resolves _ _ ht
  rw [hk] at he
  exact ⟨_,ht,he.res_eq.symm.trans hs.res_eq⟩

end Rank2.Meso
