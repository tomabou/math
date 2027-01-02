import NR15.Flag.StackHealth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Payments


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}
open NR15.Ages NR15.Tenure NR15.Boundary
variable {l a w p D : ℕ} {c c' : Mem ℕ} {U : t.Snapshot}
local notation "R" => radius t
local notation "cube" => radius t * radius t * radius t


namespace Stack



variable {z y : Sheet t} {E E' E'' : Mem ℕ} {l₁ k₁ x₁ x₂ : ℕ}

/-- The old daily charge plus the correction for any suspended logs. -/
def Pays (t : Stage F) (n f p d D : ℕ) (z y : Sheet t) (E E' : Mem ℕ) (x : ℕ) :=
  ∃ q, Bill t n f p d D z y q ∧ radius t*radius t ≤ q ∧
    x + radius t*radius t*pool (d+2) E' ≤ (d+5)*q + radius t*radius t*pool (d+2) E

namespace Pays

theorem mono (h : Pays t n f p d D z y E E' x₁) (g : x₂ ≤ x₁) :
    Pays t n f p d D z y E E' x₂ := by
  obtain ⟨q,a,b,u⟩ := h
  exact ⟨q,a,b,(Nat.add_le_add_right g _).trans u⟩

theorem before (m₀ : Same t z.view W) (b : W.valid t.array.matrix t.charge) (g : z.ok n p d)
    (pp : 0 < p) (small : D < d) (power : R ≤ p^d)
    (late : d ≤ latest p z.clocks d + D)
    (s : Pays t n f p d D (new t W) y empty E' x₁) :
    Pays t n f p d D z y E E' (cube+x₁) := by
  obtain ⟨q,a,c,r⟩ := s
  refine ⟨_,Payments.before m₀ b g pp small power late a,c.trans (Nat.le_add_left ..),?_⟩
  rw [pool_empty,mul_zero,add_zero] at r
  rw [mul_add]
  have u : cube ≤ (d+5)*(cube) := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem special (g : z.ok n p d) (a : Drop t z.view W) (D f : ℕ) :
    Pays t n f p d D z (new t W) E empty (cube) := by
  refine ⟨_,Payments.special g a D f,cube_floor _,?_⟩
  rw [pool_empty,mul_zero,add_zero]
  exact (Nat.le_mul_of_pos_left _ (show 0 < d+5 by omega)).trans (Nat.le_add_right ..)

theorem next (g : z.ok n p d) (b : z.wide)
    (u : Advance t n f z.view z.shown W Y k l q) (c₀ : Fresh p d c')
    (r : Spent R (side R z.start) p d D q l z.clocks c') (keep : z.age + 1 ≤ z.start/4)
    (a : Flow d E E' k₁ l₁) (q₀ : 1 ≤ q) (u₀ : k₁ ≤ d+3) :
    Pays t n f p d D z (z.later W Y c') E E' (daily t z.start k l q z.view+R*R*l₁) :=
  ⟨_,Payments.next g b u c₀ r keep,daily_floor _ _ _ _ _ q₀,
    a.cost (daily_floor _ _ _ _ _ q₀) u₀ le_rfl⟩

theorem end_period (g : z.ok n p d) (b : z.wide)
    (u : Advance t n f z.view z.shown W Y k l q)
    (r : Spent R (side R z.start) p d D q l z.clocks c') (last : z.start/4 < z.age+1)
    (m₀ : Same t W U) (v : U.valid t.array.matrix t.charge)
    (a : Flow d E E' k₁ l₁) (q₀ : 1 ≤ q) (u₀ : k₁ ≤ d+3) :
    Pays t n f p d D z (new t U) E empty (daily t z.start k l q z.view+R*R*l₁+cube) := by
  have h := daily_floor t z.start k l z.view q₀
  have h₁ := h.trans (Nat.le_add_right _ (cube))
  have r₀ := a.cost h₁ u₀ le_rfl
  refine ⟨_,Payments.end_period g b u r last m₀ v,h₁,?_⟩
  rw [pool_empty,mul_zero,add_zero]
  omega
end Pays

end Stack
end NR15.Payments

