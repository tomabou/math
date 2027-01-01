import FastLDMI.Window.Recode.Equal
import FastLDMI.Global.Sprint.Restore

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

def idle (m : V → V) (t : Finset V) (i : V) := decide (m i = i ∧ i ∉ t)

theorem marked (m : V → V) (t : Finset V) (i : V) (h : i ∈ t) : idle m t i = false := by
  simp [idle,h]

theorem single (m : V → V) (t : Finset V) (i : V)
    (h : idle m t i = true) : m i = i := (of_decide_eq_true h).1

def ice (m : V → V) (t : Finset V) (x : Store V K) (u : ℤ) :=
  elevate u (idle m t) x

theorem clean (m : V → V) (t : Finset V) (x : Store V K) (u : ℤ)
    (i : V) (k : i ∈ t) : (ice m t x u).q i = x.q i :=
  if_neg (by simp [marked m t i k])

def all (V : Type) [Fintype V] := (· ∈ (univ : Finset V))

theorem gate (p : Recode.Ready Q All n x L) (a : Alt Q.mat)
    (s : Singles Q t) (h : ∀ i ∈ t, x.q i % 2 = 0)
    (j : 0 ≤ u) :
    ∃ M, Epoch.Gate (Tier.plain Q) .empty (all V) t 0 u (ice Q.mate t x u) M n u ∧
      slide x.B * M = screen L Q.mat := by
  obtain ⟨M,m,r⟩ := Tier.enter p.forest a
  have b := raised m j (single Q.mate t)
  refine ⟨M,⟨⟨⟨b,freed b (fun _ _ => rfl) _,s,?_⟩,j,le_rfl,?_⟩,p.normal,?_⟩,r⟩
  · exact fun i w => (congrArg (·%2) (clean _ _ _ _ i w)).trans (h _ w)
  · intro l y N A D g e z w
    refine ⟨?_,fun i h => (h (mem_univ i)).elim⟩
    intro i u₀ k
    apply stationary w (protectedAt z (marked Q.mate t)
      (separated m j (single Q.mate t)) e.le) (fence_pos e)
    intro q h
    rw [marked _ _ _ h]
    exact Bool.false_ne_true.trans_eq (decide_eq_true (show Q.mate i = i ∧ i ∉ t from ⟨u₀,k⟩)).symm
  exact fun _ _ _ _ _ => iff_of_true (mem_univ _) (mem_univ _)

theorem restore (a : Alt Q.mat)
    (m : Epoch.Gate (Tier.plain Q) .empty (all V) t 0 u (ice Q.mate t x u) M n u)
    (r : slide x.B * M = screen L Q.mat)
    (p : Trip (Tier.plain Q) .empty (all V) t 0 u (ice Q.mate t x u) M l y H A) :
    Forest Q All y (A*L) := by
  have b := (p.beginAt m.entry).cache
  have e : slide y.B * H = screen (A*L) Q.mat := by
    rw [(Ferry.total p).1,show (ice Q.mate t x u).B = x.B from rfl,r,screen,
      ←Matrix.mul_assoc,basis_mul]
    rfl
  have q : zBlock H = A*L := by
    rw [←Global.Sprint.corner y.B,e]
    exact (screen_projects _ _).block
  have k := b.restore (fun _ _ => rfl) (Tier.Readout.all (by rw [q];exact e)) a
  rw [q] at k
  exact k

end Dock

end
end FastLDMI.Gliding
