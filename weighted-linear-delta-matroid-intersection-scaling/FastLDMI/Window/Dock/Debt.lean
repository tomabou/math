import FastLDMI.Window.Dock.Slide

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

def place (B : Numeric.Tree T W) (D : MatrixD V W) (a : W → ℕ) :=
  sites (B.shorten a) (Distance.shift B a D)

theorem same_place (s : B.Shape) (h : B.Legal (a+b))
    (p : place B D a i = place B D a j) : place B D (a+b) i = place B D (a+b) j := by
  have y : place (B.shorten a) (Distance.shift B a D) b = place B D (a+b) := by
    unfold place;rw [shift_shift s (legal_right h)];rfl
  rw [←y]
  exact project_same b p

def Back (B : Numeric.Tree T W) (D : MatrixD V W) (w : W) (x y : Store V K)
    (r : ℕ) (A : Matrix V V K) :=
  ∀ ⦃i j⦄, A⁻¹ i j ≠ 0 → place B D (wait w r) i = place B D (wait w r) j ∧
    x.q i ≤ y.q j + (r - D i w : ℕ)

theorem Port.back (z₀ : Port B D w t) (b₀ : Placed (sites B D) (fare B) x.toBed)
    (m : Trip P Y R t c θ x M l y H A)
    (q : B.Legal (wait w l.toNat)) :
    Back B D w x y l.toNat A := by
  induction m with
  | zero =>
    intro i j n
    simp only [inv_one,one_apply] at n
    split at n
    · rename_i h;subst j;exact ⟨rfl,by simp⟩
    contradiction
  | align m v ih =>
    intro i j n
    obtain ⟨k,r,b⟩ := link n
    obtain ⟨d,t⟩ := ih q r
    obtain ⟨w,f⟩ := mirror_back v (z₀.travel b₀ m q) b
    exact ⟨d.trans w,t.trans (add_le_add_left f _)⟩
  | @shift l y H A F m v ih =>
    intro i j n
    obtain ⟨k,r,b⟩ := link n
    have e : (l+1).toNat = l.toNat+1 := by have := m.nonneg;omega
    rw [e] at q ⊢
    have q₀ := q
    rw [←wait_add] at q
    have l₀ := legal_left q
    obtain ⟨d,t₀⟩ := ih l₀ r
    obtain ⟨r₀,s,f⟩ := step_back v (z₀.travel b₀ m l₀) (fun _ _ => positive) b
    have o : place B D (wait w l.toNat) i = place B D (wait w l.toNat) j := d.trans r₀
    refine ⟨by rw [← wait_add];exact same_place z₀.shape q o,?_⟩
    by_cases e₁ : (move P.mate y F 1).q j < y.q k
    · obtain ⟨a,u,h⟩ := f e₁
      have a₀ := (z₀.projected l₀).anchor _ u
      have b₁ := same_iff.mp (d.trans h.symm) _ z₀.loc
      have b₂ := z₀.after q₀ (b₁.trans a₀)
      omega
    omega

end Dock

end
end FastLDMI.Gliding
