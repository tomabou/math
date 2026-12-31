import Rank2.Meso.Entry
import Rank2.OnlineLocal.Sum

/-! Carry a probe column through the shift using only the old column and the left correction factor. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso.Cache
open Matrix Run Code Pencil Polynomial
open Forest Internal Transfer
open Forest Internal Transfer Forest.Stripe Forest.Circuit

open Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}


abbrev ProbeStep (m n p s : ℕ) := Both (Change m n p s) (Mat (Line m) Unit)

def probe (n p : ℕ) (σ : Fin s ↪ Fin m) :
    Code (ProbeStep m n p s) (Mat (Line m) Unit) :=
  matrix (Bank.add (Code.get .snd)
    (fun i k => Code.fixedSum fun j : Line s =>
      .mul (Code.get (.seq (.seq .fst .snd) .fst) i j)
        (Code.get .snd (Bundle.atLine σ j) k)))

omit [DecidableEq K] in
theorem probe_eq (ha : Applied L C R S σ x y F) (v : Probe p K) :
    moveR C S R * v = R*v + Matrix.of F.2.1 * (R*v).submatrix (Bundle.atLine σ) id := by
  have he := ha.right
  obtain ⟨T,_,rfl⟩ := ha.fromStrip
  rw [moveR,Matrix.add_mul,←he,Matrix.mul_assoc (Matrix.of _),
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

theorem probe_ok (ha : Applied L C R S σ x y F)
    (hf : Low g h (Change m n p s) F) (hv : Small g h (R*v)) :
    Meets ((probe n p σ).run (height g) (F,R*v)) (moveR C S R * v)
      (80*width m*width s) (Delay.entryH s h) := by
  have hv' := Delivers.saved hv (A := Change m n p s) F
  have he := (Cost.fst hf (D := Mat (Line m) Unit) (R*v)).right.left
  have ht := Delivers.read he.run he.low
  let t : Bank (ProbeStep m n p s) (Line m) Unit :=
    fun i k => Code.fixedSum fun j : Line s =>
      .mul (Code.get (.seq (.seq .fst .snd) .fst) i j)
        (Code.get .snd (Bundle.atLine σ j) k)
  have hm : Delivers g t (F,R*v) (Matrix.of F.2.1 * (R*v).submatrix (Bundle.atLine σ) id)
      (Fintype.card (Line s)*(4+(4+1)+1)+1) (Fintype.card (Line s)*(h+h+2+3)+2) := by
    intro i k
    rw [Matrix.mul_apply]
    exact Gives.fixedSum fun j => (ht i j).mul (hv' (Bundle.atLine σ j) k)
  have hu := (hv'.add hm).pack
  rw [probe_eq ha]
  refine hu.weaken ?_ ?_
  · rw [line_size,line_size,Fintype.card_unit]
    unfold matCost width
    ring_nf
    omega
  · rw [line_size]
    unfold Delay.entryH
    ring_nf
    omega

end Rank2.Meso.Cache
