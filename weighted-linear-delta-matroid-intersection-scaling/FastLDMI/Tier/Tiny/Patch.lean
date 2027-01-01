import FastLDMI.Tier.Tiny.Cross

/-! # One invocation of the local patch on the ambient axes -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Isle
variable {t : ℕ} {alg : FastLDMI.Small.Patch V W K}

theorem apply_patch (s : FastLDMI.Small.Service n m 4 t alg) (p₀ : Pocket m P Y C h x L)
    (r : Raise P Q D J) (j : (D ∩ C).Nonempty)
    (p : Tag m D P.mate P.pay (inside C) h x.q (x.nodes h)) (u : Q.offset = P.offset)
    (v : Axis V) (w : Axis W) (a : v.len ≤ n) (b : w.len ≤ 3*n) (e : m^2 ≤ 4*n)
    {E : Matrix W V K} {o : W → V → Pulse K}
    (cost : ∀ i l, l ∈ C → (o i l).val = E i l ∧ (o i l).time ≤ 200) :
    (alg v w C h x (D ∩ C) P.mate P.pay Q.pay o).Ensures (Fixed m Q Y C x L E)
      (t * (n*C.card+C.card^3) * (D ∩ C).card) := by
  obtain ⟨X,f,g,b₀⟩ := p₀.given r j p
  obtain ⟨h,t⟩ := s.run v w a b e b₀ cost
  exact ⟨fixed p₀ g f u h,t⟩

theorem small_factor (x : C.card < m) (y : m^2 ≤ 4*n) :
    n*C.card + C.card^3 ≤ 5*n*m := by
  have t := Nat.mul_le_mul_left n x.le
  have e := Nat.mul_le_mul ((Nat.pow_le_pow_left x.le 2).trans y) x.le
  nlinarith

theorem time_le (x : C.card < m) (y : m^2 ≤ 4*n) :
    t * (n*C.card+C.card^3) * (D ∩ C).card ≤
      5 * t * n * m * (D ∩ C).card := by
  apply Nat.mul_le_mul_right
  calc
    _ ≤ t * (5*n*m) := Nat.mul_le_mul_left _ (small_factor x y)
    _ = _ := by ring

end
end FastLDMI.Tier.Tiny
