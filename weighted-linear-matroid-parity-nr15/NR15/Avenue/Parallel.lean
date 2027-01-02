import NR15.Tower.Complete

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Avenue

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}


theorem common (h : Trail a b L) (e : width a b L i ≤ d) (y : d < high a i)
    (m : high a i + t = high b i + d) (z : j ∈ zone a d i) :
    width a b L j ≤ d ∧ high a j + t = high b j + d := by
  induction h generalizing d with
  | nil =>
    have f := Nat.add_left_cancel m
    simp [Ridge.width,low,f]
  | @cons b r L v w ih =>
    have q := v.height i
    have q' := v.height j
    obtain ⟨u,o⟩ := v.same y.le z
    rw [Trail.step v i w] at e
    let k := d + r.rise i - r.fall i
    have f : d + r.rise i = k + r.fall i := by unfold k;omega
    rw [(v.zone_eq y.le f).2.1] at z
    obtain ⟨g,j₀⟩ := ih (d:=k) (by omega) (by omega) (by omega) z
    rw [Trail.step v j w,u,o]
    constructor <;> omega

def dest (a b : Deck F n) (L : List (Stroke F n)) (i : Fin n) (d : ℕ) :=
  high b i - low b i L + (d - width a b L i)

theorem target (h : Trail a b L) (e : width a b L i ≤ d) :
    high a i + dest a b L i d = high b i + d := by
  unfold dest
  have := h.shift i
  have := h.last i
  omega

theorem dest_succ (e : width a b L i ≤ d) :
    dest a b L i (d+1) = dest a b L i d + 1 := by
  unfold dest;omega

theorem dest_inj (e : width a b L i ≤ d) (y : width a b L i ≤ t)
    (r₀ : dest a b L i d = dest a b L i t) : d = t := by
  unfold dest at r₀;omega


end NR15.Avenue
