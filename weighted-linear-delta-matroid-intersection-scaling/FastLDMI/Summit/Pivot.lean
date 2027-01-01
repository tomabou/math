import FastLDMI.Summit.Charge

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Summit
open Polar Arbor Global Global.Marked Pulse
noncomputable section
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A : Mat (Axes T I) K} {y : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G H : Square T I K}
    {N M u R τ β fee n : ℕ} {kern : MM.Kernels} {v : Axis (Axes T I)}
    {t : Finset T} {d : Finset I}
    {ε b c : ℝ} {m i : ℕ} {data : Label m i}
variable [DecidableEq K]


def pivot (kern : MM.Kernels) (v : Axis (Axes T I)) (M R : ℕ) (pos : 0 < v.len)
    (X : Store (Axes T I) K) (G : Square T I K) (B : Mat (Axes T I) K)
    (_ : Finset T) (p : Pay T I) (A : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) (q : Pay T I) : Pulse (Marked.State T I K) := do
  let μ ← pairs v
  let D ← Forward.selectedAxes v t d
  let r ← flip v p D
  let z ← Reframe.run v M kern pos μ (Matrix.of B) (Matrix.of A) D X G
  let Y ← Pulse.fst z
  let H ← Pulse.snd z
  Dell.run kern v M R D μ r q Y H

abbrev swap (kern : MM.Kernels) (v : Axis (Axes T I)) (M : ℕ) (pos : 0 < v.len)
    (X : Store (Axes T I) K) (L : Square T I K) (F : Chart T I K)
    (A : Mat (Axes T I) K) (t : Finset T) (d : Finset I) :=
  Reframe.run v M kern pos mate (plant F).mat (Matrix.of A) (axes t d) X (table F L)

theorem pivot_ok (kern : MM.Kernels) (v : Axis (Axes T I)) (M R : ℕ) (pos : 0 < v.len)
    (X : Store (Axes T I) K) (L : Square T I K) (F : Chart T I K)
    (A : Mat (Axes T I) K) (t : Finset T) (d : Finset I) (q : Pay T I) :
    let a := pivot kern v M R pos X (table F L) F.mat F.live (plant F).pay A t d q
    let z := swap kern v M pos X L F A t d
    let b := Dell.run kern v M R (axes t d) mate (plant (F.forward A t d 0)).pay q z.val.1 z.val.2
    a.val = b.val ∧ a.time ≤ 100*(v.len+1)+z.time+b.time := by
  have bound : (pairs v).time + 1 + ((Forward.selectedAxes v t d).time + 1 +
      ((flip v (plant F).pay (axes t d)).time + 1 + 7)) ≤ 100*(v.len+1) := by
    have h₁ := (pairs_ok v).2
    have h₂ := Forward.selected_time v t d
    have h₃ := (flip_ok v F A t d).2
    omega
  simp only [pivot,bind_val,bind_time,(pairs_ok v).1,Forward.selected_val,(flip_ok v F A t d).1,
    Pulse.fst,Pulse.snd]
  refine ⟨rfl,?_⟩
  exact (show ∀ x y z r s b : ℕ, x+1+(y+1+(z+1+7)) ≤ b →
    x+1+(y+1+(z+1+(r+1+(2+1+(2+1+s))))) ≤ b+r+s by intros;omega)
    _ _ _ _ _ _ bound

def handler (kern : MM.Kernels) (v : Axis (Axes T I)) (M R : ℕ) (pos : 0 < v.len) :
    Handler T I K :=
  ⟨watch kern v M R,pivot kern v M R pos⟩


end
end FastLDMI.Summit
