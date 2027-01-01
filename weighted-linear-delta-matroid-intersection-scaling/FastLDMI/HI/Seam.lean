import FastLDMI.HI.Strip

/-!
# Eliminating two positions lying on the same side of every cut

Their pair price is zero. The two-edge route of any newly introduced
contact therefore satisfies the lower bound by the triangle inequality.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {U K : Type} [DecidableEq U] [Field K] {A : Mat U K} {b r i j : U}
  {L : CutList U} {p : U → ℤ}

def Coincident (L : CutList U) (b r : U) := ∀ e ∈ L, b ∈ e.1 ↔ r ∈ e.1

def FeasiblePrices (A : Mat U K) (L : CutList U) (p : U → ℤ) :=
  ∀ x y, Edge A x y → CutList.dist L x y ≤ p x + p y

theorem triangle (L : CutList U) (x y z : U) :
    CutList.dist L x z ≤ CutList.dist L x y + CutList.dist L y z := by
  induction L with
  | nil => simp [CutList.dist]
  | cons e l ih =>
    simp only [CutList.dist,List.map_cons,List.sum_cons] at ih ⊢
    by_cases m : x ∈ e.1 <;> by_cases n : y ∈ e.1 <;> by_cases k : z ∈ e.1 <;>
      simp only [m,n,k,iff_self,not_true_eq_false,iff_false,iff_true,if_true,if_false] <;> omega

namespace Coincident
variable (h : Coincident L b r)
include h

omit [DecidableEq U] in
theorem symm : Coincident L r b := fun _ m => (h _ m).symm

theorem left (x : U) : CutList.dist L b x = CutList.dist L r x := by
  unfold CutList.dist
  congr 1
  exact List.map_congr_left fun _ m => by simp only [h _ m]

theorem zero : CutList.dist L b r = 0 := by
  rw [h.left]
  simp [CutList.dist]

theorem across (c : FeasiblePrices A L p) (price : p b + p r = 0)
    (ib : Edge A i b) (rj : Edge A r j) :
    CutList.dist L i j ≤ p i + p j := by
  have x := c i b ib
  have y := c r j rj
  have t := triangle L i b j
  rw [h.left] at t
  omega

theorem strip_contact (a : Alt A) (c : FeasiblePrices A L p)
    (eq : p b + p r = CutList.dist L b r) : FeasiblePrices (strip A b r) L p := by
  intro x y e
  rw [h.zero] at eq
  rcases strip.path a e with hit|⟨u,v⟩|⟨u,v⟩
  · exact c _ _ hit
  · exact h.across c eq u v
  exact h.symm.across c ((add_comm _ _).trans eq) u v

end Coincident
end FastLDMI.HI
