import FastLDMI.Window.Dock.Debt

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Dock
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
variable {T V W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq W]
  {B : Numeric.Tree T W} {D : MatrixD V W} {w : W}
  {Q : Arbor.Input V K} {P : Book V K} {Y : Bin V K}
  {s t : Finset V} {x y z : Store V K} {M H : Polar.Change V K}
  {X A L : Matrix V V K} {v : Axis V} {i j k : V}
  {u l c θ : ℤ} {n d N κ : ℕ} {R : V → Prop}
  {F : Decision V K} {β : MM.Bank} {ε γ : ℝ}

variable [DecidableEq T] {a b : W → ℕ} {r p : ℕ}

def toll (B : Numeric.Tree T W) (D : MatrixD V W) (a : W → ℕ) (i j : V) :=
  fare (B.shorten a) (place B D a i) (place B D a j)

theorem toll_symm (i j : V) : toll B D a i j = toll B D a j i :=
  congrArg Int.ofNat (dist_comm _ _)

theorem toll_le (s : B.Shape) (z : B.Legal (a+b)) (i j : V) :
    toll B D (a+b) i j ≤ toll B D a i j := by
  unfold toll place sites
  rw [←shift_shift s (legal_right z),←shorten_add]
  exact Int.ofNat_le.mpr (contraction _ _ _ _)

theorem shield_after (s : B.Shape) (h : w ∈ B.verts)
    (z : B.Legal (a + wait w r)) (v : a w = 0) (d : W → ℕ) :
    min r (d w) ≤ project B a d w := by
  obtain ⟨y,e,k⟩ := project_eq a d w s.nonempty
  by_cases m : y = w
  · rw [k,m,v];omega
  have p := base (s.shorten a) h (waiting (legal_right z)) e m
  omega

theorem credit (s : B.Shape) (h : w ∈ B.verts) (g : ∀ i, Label B (D i))
    (z : B.Legal (wait w r)) (b : r ≤ D j w) :
    toll B D (wait w r) i j + (r - D i w : ℕ) ≤ fare B (sites B D i) (sites B D j) := by
  by_cases e : r ≤ D i w
  · rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero,add_zero]
    exact Int.ofNat_le.mpr (contraction _ _ _ _)
  have k : project B (wait w r) (D i) w = 0 := by
    have y := project_direct (D i) (wait w r) h
    rw [same] at y;omega
  have v := project_direct (D j) (wait w r) h
  rw [same] at v
  have q : D j w ≤ D i w + dist B (point B (D i)) (point B (D j)) :=
    (dist_le.mp (le_refl (dist B (point B (D i)) (point B (D j)))) ⟨w,h⟩).2
  unfold toll place sites Distance.shift fare
  rw [((g i).projected s z).anchor ((g j).projected s z) h k]
  omega

theorem credit_after (s : B.Shape) (h : w ∈ B.verts) (g : ∀ i, Label B (D i))
    (z : B.Legal (a + wait w r)) (v : a w = 0) (b : r ≤ D j w) :
    toll B D (a+wait w r) i j + (r - D i w : ℕ) ≤ toll B D a i j := by
  have j₀ : r ≤ Distance.shift B a D j w := by
    have w := shield_after s h z v (D j)
    exact (min_eq_left b).symm.trans_le w
  have y := credit (i:=i) (D:=Distance.shift B a D) (s.shorten a) h (fun i => (g i).projected s (legal_left z))
    (legal_right z) j₀
  have m : (D i w) ≥ Distance.shift B a D i w := by
    exact (project_direct (D i) a h).trans (Nat.sub_le ..)
  unfold toll place at y ⊢
  rw [shift_shift s (legal_right z),shorten_add] at y
  exact (add_le_add (le_refl _) (Int.ofNat_le.mpr (Nat.sub_le_sub_left m _))).trans y

end Dock

end
end FastLDMI.Gliding
