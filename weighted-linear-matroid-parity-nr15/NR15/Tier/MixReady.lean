import NR15.Tier.MixAction
import NR15.Tier.MixLocalBound
import NR15.Tier.MixCost
/-! A nonempty selected product can be charged to one small star.
The gate limits only its actual row count. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)

variable {R D : ℕ} {dark : Bool} {G : Grid F}


structure Bounds (b : Hybrid F) (N R : ℕ) (θ : ℝ) : Prop where
  scale : 1 < R
  high : R ≤ N
  rows : 17*(Digit.height b.a.d.x+1) ≤ R
  width : b.n ≤ N
  pairs : b.a.d.t.pairs ≤ N
  count : b.a.d.t.rows ≤ N
  exponent : 0 ≤ θ
  gate : (b.a.gate:ℝ) ≤ (R:ℝ)^θ

theorem loaded (j : ℕ) :
    pairs (Passage.x (b.pass α β R D dark G) j) = b.a.d.load j := by
  change pairs (packets b.a.book (census b.a.d.t.pairs b.a.book) j) = _
  rw [packets_eq]
  rfl

theorem list_bound (j : ℕ) :
    (Passage.list (b.pass α β R D dark G) j).1 ≤ 2*b.a.d.load j := by
  have q := Fintype.card_le_of_injective _
    (Stream.map_inj (Passage.indexed (b.pass α β R D dark G) j))
  rwa [Fintype.card_fin,Fintype.card_fin,b.loaded] at q

theorem active {j : ℕ} (l : j < b.n) (t : Passage.doIt (b.pass α β R D dark G) j = true) :
    ∃ i : b.J, key i = j ∧ b.a.Small i := by
  obtain ⟨s,w⟩ := Bool.and_eq_true_iff.mp t
  have v := (of_decide_eq_true s).trans_le
    (b.list_bound α β (R:=R) (D:=D) (dark:=dark) (G:=G) j)
  obtain ⟨i,rfl⟩ := (b.a.d.active j l).mp (by omega)
  exact ⟨i,rfl,(b.mass_at α β (R:=R) (D:=D) (dark:=dark) (G:=G) i).symm.trans_le (of_decide_eq_true w)⟩

variable {N : ℕ} {θ : ℝ} (w : b.Bounds N R θ)
include w

theorem fit {i : b.J} (h : b.a.Small i) :
    Thin.Fits R (rack (b.a.d.box i)) θ := by
  refine ⟨w.scale,rack_pos _,?_,w.exponent,?_⟩
  · have := w.rows
    have t := b.a.d.rows_small i
    unfold rack
    omega
  have e : (rows (b.a.d.box i):ℝ) ≤ (R:ℝ)^θ :=
    (Nat.cast_le.mpr h).trans w.gate
  have t := Real.one_le_rpow (Nat.one_le_cast.mpr w.scale.le) w.exponent
  unfold rack
  unfold rows at e
  push_cast at e ⊢
  linarith

theorem ready {j : ℕ} (l : j < b.n) (t : Passage.doIt (b.pass α β R D dark G) j = true) :
    let a := b.pass α β R D dark G
    Thin.Fits (Passage.R a) (rack (Passage.x a j)) θ ∧
      (palette (Passage.s a j)).1.1 ≤ rack (Passage.x a j) := by
  obtain ⟨i,rfl,h⟩ := b.active α β l t
  dsimp only
  rw [b.x_at,b.s_at α β h]
  exact ⟨b.fit w h,(b.a.d.result α β i).size⟩

theorem pass_valid
    (t : ∑ j ∈ range b.n, Passage.units (b.pass α β R D dark G) j ≤ 128*N*R) :
    Passage.Valid (b.pass α β R D dark G) N θ := by
  refine ⟨w.scale,w.high,w.width,?_,t,fun _ => b.ready α β w⟩
  simp only [b.loaded,← Finset.mul_sum]
  change 2*(∑ j ∈ range b.a.d.n, b.a.d.load j) ≤ _
  rw [b.a.d.sum_payload]
  exact Nat.mul_le_mul_left _ w.pairs

end Hybrid
end NR15.Tier.Market
