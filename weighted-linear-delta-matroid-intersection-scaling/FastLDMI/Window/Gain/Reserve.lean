import FastLDMI.Window.Gain.Transition

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform
noncomputable section
namespace Gain
open Tier.Sectional (Closed Merges)
open Crown
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C F G E J T H U : Finset V} {m σ : V → V}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {L : Polar.Change V K}
  {x y z w : Store V K} {v : Axis V} {n b e d : ℕ}
  {D : Motion.Decision V K} {order : List V} {κ : ℕ}

def mass (n : ℕ) (F : Finset V) (m : V → V) :=
  (n-Crown.spare Fᶜ m) + 2*Crown.spare F m

def stock (n : ℕ) (F : Finset V) (m : V → V) :=
  area F m + (n+1)*(mass n F m + (n * Nat.log 2 n - light Fᶜ m))

def events (x y : Store V K) (D : Motion.Decision V K) := 2*rise x D + fall x D y

def work (n : ℕ) (x y : Store V K) (D : Motion.Decision V K) :=
  joins x D + (n+1)*(events x y D + dim x D y)

theorem spare_bound (E : Finset V) (m : V → V) :
    Crown.spare E m ≤ Fintype.card V :=
  (Crown.spare_bound E m).trans (card_le_univ _)

theorem mass_bound (F : Finset V) (m : V → V) :
    mass (Fintype.card V) F m ≤ 3*Fintype.card V := by
  have := spare_bound F m
  unfold mass; omega

def limit (n : ℕ) := (n+1)^2*(4+Nat.log 2 n)

theorem stock_bound (F : Finset V) (m : V → V) :
    stock (Fintype.card V) F m ≤ limit (Fintype.card V) := by
  have t := mass_bound F m
  have a := (area_bound F m).trans (Nat.pow_le_pow_left (card_le_univ _) _)
  unfold stock limit
  apply le_trans (b:=(Fintype.card V)^2+(Fintype.card V+1)*
      (3*Fintype.card V+Fintype.card V*Nat.log 2 (Fintype.card V)))
  · gcongr; exact Nat.sub_le _ _
  ring_nf; omega

theorem Transition.mass_le (p : Transition F x y D) :
    mass (Fintype.card V) F x.m + events x y D ≤ mass (Fintype.card V) (full D) y.m := by
  have := p.up
  have := p.down
  have := spare_bound Fᶜ x.m
  unfold mass events
  omega

theorem Transition.stock_le (p : Transition F x y D) :
    stock (Fintype.card V) F x.m + work (Fintype.card V) x y D ≤
      stock (Fintype.card V) (full D) y.m := by
  have k : light Fᶜ x.m ≤ Fintype.card V * Nat.log 2 (Fintype.card V) :=
    (light_bound Fᶜ x.m).trans
      (Nat.mul_le_mul (card_le_univ _) (Nat.log_mono_right (card_le_univ _)))
  unfold stock work
  rw [Nat.add_add_add_comm,← Nat.mul_add]
  refine Nat.add_le_add p.cross (Nat.mul_le_mul_left _ ?_)
  have := p.mass_le
  have := p.thin
  omega

end Gain

end
end FastLDMI.Gliding
