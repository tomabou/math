import FastLDMI.Even.Test

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Even
open Star
noncomputable section

variable {I V K : Type} [Fintype I] [DecidableEq I] [Field K]
    [Fintype V] [DecidableEq V] {A : Mat I K} {S T U : Finset I}
    {x y h i : I} {d t u : Finset V} {p j : V} {l m n : ℕ}

open MvPolynomial
variable {a b z : MvPolynomial V K} {c : K}

open Sum
variable {D : Mat (Axes I V) K} {R : Finset (Axes I V)} {s : Finset V}


open Pf
theorem variation (a : Alt D) (q : Disjoint R (pool I d)) (m : p ∈ d)
    (f : p ∉ s) (z : V → K) :
    let U := R ∪ pool I d
    let x := (inr (inl p) : Axes I V)
    let y := (inr (inr p) : Axes I V)
    pf (shifted D (insert p s) z) U =
      pf (shifted D s z) U + z p * (sign K U x * sign K (U.erase x) y) *
        pf (shifted D s z) (R ∪ pool I (d.erase p)) := by
  let U := R ∪ pool I d
  let x := (inr (inl p) : Axes I V)
  let y := (inr (inr p) : Axes I V)
  have x₀ : x ∉ R := disjoint_right.mp q (by simp [x,pool,m])
  have y₀ : y ∉ R := disjoint_right.mp q (by simp [y,pool,m])
  have e : R ∪ pool I (d.erase p) = (U.erase x).erase y := by
    ext b; rcases b with _|(_|_) <;>
      simp [x,y,U,pool,mem_erase] at * <;> grind
  rw [e]
  refine Pf.variation (shift_alt a _ _) (shift_alt a _ _)
    (by simp [x,pool,m]) (by simp [x,y,pool,m]) ?_ ?_ ?_
  · rintro (u|(u|u)) hu (v|(v|v)) hv <;>
      simp only [shifted,extra,mem_insert,x] at * <;> grind
  · rintro (u|(u|u)) hu <;> simp only [shifted,extra,mem_insert,x,y] at * <;> grind
  · simp [x,y,shifted,extra,f]

def expanded (D : Mat (Axes I V) K) (s : Finset V) :=
  shifted (fun i j => Generic.incl V K (D i j)) s (Generic.X K)

theorem plain_alt (w : Alt D) :
    Alt (fun i j => Generic.incl V K (D i j)) := by
  exact ⟨fun i => by rw [w.diag,map_zero],fun i j => by rw [w.skew i j,map_neg]⟩

theorem expanded_alt (w : Alt D) (s : Finset V) : Alt (expanded D s) :=
  shift_alt (plain_alt w) _ _


end
end FastLDMI.Even
