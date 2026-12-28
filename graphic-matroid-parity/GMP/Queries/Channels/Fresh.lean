import GMP.Queries.Channels.Previous
import GMP.Queries.Epoch.Calendar

/-!
# The fresh cuts of a date

At most D new comparisons per channel are assumed. We charge a
slot for every possible comparison, including equality, duplicate
values and padding.
-/

namespace GMP.Queries.Channels

open GMP.Cost GMP.Structures.Generation
open Anchor (Threshold Guide)
open Keys (Bit)

variable {Z R : Type} {p : One Z} {m : Shape Z}
  {z : Z} {d b D : ℕ} {g : ℕ → ℕ → ℕ} {v w : Guide R d}

structure Fresh (v w : Guide R d) (g : ℕ → ℕ → ℕ) (D : ℕ) : Prop where
  channels : w.C = v.C
  scale : w.scale = v.scale
  template : w.seed = v.seed
  remaining : ∀ c < v.C, w.fuel c + D ≤ v.fuel c
  prior : ∀ c q, w.cuts c q → v.cuts c q ∨ (c < v.C ∧ ∃ j < D, g c j = q)

theorem issued (a : Emits m p z v.C D b g) (k : Fresh v w g D) :
    Stack.Issued (produce m p) z v w ((v.C*D+1)*rate b) (v.C*D) := by
  obtain ⟨back,u,t⟩ := a.produce
  obtain ⟨l,y⟩ := Prod.mk.inj k.scale
  obtain ⟨h,e⟩ := Prod.mk.inj y
  refine ⟨back,t.trans (Nat.mul_le_mul_left _ (by unfold rate; omega)),u.length.le,
    ⟨u.fits.1,?_⟩,k.channels,l,h,e,k.template,?_,?_⟩
  · intro c hc
    exact (u.fits.2 c hc).trans ((Nat.le_add_left _ _).trans (k.remaining c hc))
  · intro c i hi
    rcases k.prior _ _ hi with old|⟨hc,j,hj,rfl⟩
    · exact .inl old
    · exact .inr (u.mem hc hj)
  · intro c hc
    have lim : Stack.load (Stack.records (produce m p z).1.2 (produce m p z).1.2.1) c ≤ D :=
      u.fits.2 c hc
    exact Nat.le_sub_of_add_le ((Nat.add_le_add_left lim _).trans (k.remaining c hc))

def fuel (W t D : ℕ) : Anchor.Fuel := fun _ => Epoch.remaining W t*D

theorem bounded {W H A k : ℕ} (pw : 0 < W) (a : W*D*A ≤ k*H) (t C : ℕ) :
    Anchor.Bounded (fuel W t D) C H A k :=
  fun _ _ => (Nat.mul_le_mul_right A (Nat.mul_le_mul_right D (Epoch.remaining_le pw t))).trans a

theorem spend {W t : ℕ} (pw : 0 < W) (a : ¬ W ∣ t+1) (c D : ℕ) :
    fuel W (t+1) D c+D = fuel W t D c := by
  rw [fuel,fuel,← Nat.succ_mul,Nat.succ_eq_add_one,Epoch.remaining_step pw a]

end GMP.Queries.Channels
