import FastLDMI.TS2.Border.Neutral
import FastLDMI.Global.Finder.Purity
import FastLDMI.TS2.Gauge.Balance

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Border

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {J : Finset V}
    {B Q : Matrix V V K} {f r z : V → K} {u : K}

open Launch Gauge Activation Current Recursive
variable {m : ℕ} {S : Chart (Nodes m) (Fin m) K}
    {α g : Labels m → K} {D : Finset (Fin m)} {G A : PairTable m K}

variable {x : Recursive.Result m K} {w : Fin m → ℕ}
    {L : Matrix (Space m) (Space m) K} {y : Store (Space m) K} {c : ℤ}

theorem optionals (S : Chart (Nodes m) (Fin m) K) (α : Labels m → K)
    (i j : Labels m) :
    (first S α).mat (inr i) (inr j) = S.mat (inr i) (inr j) := by
  have h := center S α 0 i j
  rwa [probe,sub_apply,Gauge.apart _ (by simp [side]) (by simp [side]),sub_zero] at h

theorem honest (p : Valid A w x) (n : Legal A) (α : Labels m → K) :
    Global.Finder.Honest (first x.face.chart α) := by
  intro J t r _
  obtain ⟨D,rfl⟩ := (Arbor.paired x.face.chart _).mp t
  have z : axes (∅ : Finset (Nodes m)) D = (D.disjSum D).image inr := by
    ext i;rcases i with i|i <;> simp [axes]
  rw [z] at r
  have a := (reg_image (A:=Matrix.submatrix x.face.chart.mat inr inr)
    (B:=(first x.face.chart α).mat) (s:=D.disjSum D) (j:=inr) Sum.inr_injective
    (fun i _ j _ => (optionals _ _ i j).symm)).mp r
  rw [p.same] at a
  rw [n.none _ (pullReg p.invertible (boundary p D) a)]
  simp [axes]

def bill (S : Chart (Nodes m) (Fin m) K) (D : Finset (Fin m)) :=
  cost (plant S).pay (axes ∅ D)

def signal (x : Recursive.Result m K) (α : Labels m → K) := first x.face.chart (x.gauge *ᵥ α)
def testRow (x : Recursive.Result m K) (g : Labels m → K) := source (x.gauge *ᵥ g)
def Best (A : PairTable m K) (S : Chart (Nodes m) (Fin m) K)
    (α g : Labels m → K) (k : ℤ) :=
  ∀ D : Finset (Fin m), KernelTest A (D.disjSum D) α g → k ≤ bill S D

theorem paid (p : Valid A w x) (b : Best A x.face.chart α g c) :
    Bound (signal x α) (main m) (side m) (testRow x g) c := by
  intro J t
  obtain ⟨D,rfl⟩ := (Arbor.paired x.face.chart _).mp t.1
  exact b D ((translate_test p α g D).mp t)

end Border

end
end FastLDMI.TS2
