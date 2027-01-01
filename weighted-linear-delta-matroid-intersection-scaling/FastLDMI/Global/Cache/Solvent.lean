import FastLDMI.Global.Cache.Ticket

/-! # Charging all cache transitions at the common rate -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}



namespace SizePlan
open Delivery
variable {ε : ℝ} {q : Arithmetic ε} {w : Axis V} {d₀ : Label m i}


theorem recurring (b : N ≤ M^2) (f : ℕ) :
    f*N^2 ≤ f*N*M*M := by
  rw [Nat.mul_assoc (f*N), Nat.mul_assoc f, ← pow_two, pow_two N]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)

theorem excess (a b t d : ℕ) (h : a ≤ 4*b*N*M) :
    a*(t+2*d) ≤ 8*b*N*M*(M+t+d) := by
  calc
    _ ≤ 4*b*N*M*(2*(M+t+d)) := Nat.mul_le_mul h (by omega)
    _ = _ := by ring

variable (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u d₀)


theorem solvent : (rig q K h).Solvent (annual q N*N*d₀.M) := by
  let r := rig q K h
  have a : portion q N ≤ annual q N := by unfold annual;omega
  have z := recurring h.size.cover (portion q N)
  have c := Nat.mul_le_mul_right d₀.M (Nat.mul_le_mul_right d₀.M (Nat.mul_le_mul_right N a))
  refine ⟨verified q K h,?_,(read q K h).trans (z.trans c),(walk q K h).trans (z.trans c),?_⟩
  · change r.initialCost ≤ annual q N*N*d₀.M*N
    exact (setup q K h).trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a)).trans_eq
      (by ring))
  · intro F Q t d s
    obtain ⟨j,e,l⟩ := pivot_call q K h (Q:=Q) s
    have w := (walk q K h).trans (z.trans (Nat.mul_le_mul_left _
      (show d₀.M ≤ d₀.M+t.card+d.card by omega)))
    have x := excess _ _ t.card d.card (tariff q K h)
    refine ⟨j,e,?_⟩
    change _ ≤ annual q N*N*d₀.M*(d₀.M+t.card+d.card)
    conv_rhs => unfold annual; simp only [Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add w l) x

end SizePlan

end
end FastLDMI.Global.Cache
