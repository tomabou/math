import FastLDMI.Global.Sprint.Ready
import FastLDMI.Global.Grid.Doubled

/-! # Correctness of the complete high unit motion -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Sprint
open Numeric Distance Arbor Tier Polar Gliding Gliding.Canopy
noncomputable section
variable {T W I V K : Type} [Field K] [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq W] [DecidableEq I] [DecidableEq V]
  {B : Numeric.Tree T W} {P : Finset W} {S : Chart T I K}
  {U U' : Store (Axes T I) K} {D : MatrixD (Axes T I) W}
  {A G L : Square T I K} {x y : Store V K} {p : Motion.Decision V K}
  {m N n d j : ℕ} {k : ℤ} {R : V → Prop}
  {X Y H C : Matrix V V K} {M : Polar.Change V K} {Q : Arbor.Input V K}
  {a : Axis W} {v : Axis V} {ε γ : ℝ} {β : MM.Bank}

variable {v₀ : Axis (Axes T I)} {δ : W → ℕ}

def work (B : Numeric.Tree T W) (U : Store (Axes T I) K)
    (G : Square T I K) (t : Finset T) (P : Finset W) : Work T I K W :=
  ((U,B.pos,t,P),G)

variable [DecidableEq K]

theorem phase (v₀ : Axis (Axes T I)) (h : SetUp B S D U)
    (init : ∃ L, Forest (plant S) All U L ∧ G = Table.inBasis L (-(plant S).mat))
    (c : Tier.Normal (allRows T I) .empty All U)
    (e : δ = duration P 1) (legal : B.Legal δ)
    (safe : ∀ v ∈ P, ∀ g, B.AtGap S v g → 2 ≤ g) :
    let z := plain v₀ (work B U G S.live P)
    SetUp (B.shorten δ) (S.priceUp (B.prices δ))
      (Distance.shift (twice B) (double δ) D) z.1 ∧
    Tracks (allRows T I) (plant S) U 2 z := by
  subst δ
  have l := twice_legal legal
  rw [double_duration] at l
  have q := tracks v₀ h init c l (by simpa using safe)
  have r := h.raise v₀ legal (by simpa using safe)
  rw [← iterate_first (H:=G)] at r
  exact ⟨r,q⟩

theorem motion (f : Flight.Fleet β ε γ) (u : 0 < v₀.len) (r : v₀.len ≤ N)
    (t : Axis T) (a : Axis W) (i : T) (h : SetUp B S D U)
    (init : ∃ L, Forest (plant S) All U L ∧ G = Table.inBasis L (-(plant S).mat))
    (c : Tier.Normal (allRows T I) .empty All U)
    (e : δ = duration P 1) (legal : B.Legal δ)
    (safe : ∀ v ∈ P, ∀ g, B.AtGap S v g → 2 ≤ g) (m : ℕ) :
    let E := (Sweep.doubled a v₀ B i δ D).val
    (run t a v₀ β (work B U G S.live P)).Ensures
      (fun s => Ready (B.shorten δ) E (S.priceUp (B.prices δ)) s.1 s.2 ∧
        Global.Shift m U s.1 2) (allowance γ ε N) := by
  obtain ⟨p,w⟩ := phase v₀ h init c e legal safe
  obtain ⟨_,o⟩ := h.ready
  obtain ⟨g,b⟩ := run_ok f u r t a _ w o.alt
  have y := finalize (S:=S.priceUp (B.prices δ)) p m w g
  exact ⟨⟨y.1.relabel (Sweep.doubled_ok a v₀ i δ D h.shape legal o.grid.label),y.2⟩,b⟩

end
end FastLDMI.Global.Sprint
