import Rank2.Internal.PeelLast
import Rank2.Catch.Orbit

/-! The multiplier of a primitive cycle differs from one. This is a
consequence of surjectivity, including in characteristic two. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

namespace Chase
open Finset
open scoped Classical
variable {σ : Equiv.Perm (Line m)} {u₀ : Cover m}


structure Loop (u : Cover m) (e : T) (q : ℕ) : Prop where
  back : jump u e (q+1) = e
  first : ∀ i < q, jump u e (i+1) ≠ e

theorem loop_ne (hl : l.Sound g h) (hs : Loop l.page e q) :
    gain l e (q+1) ≠ 1 := by
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (invertible hl)
    (Pi.single (pick l.page e) 1)
  have ht : Checks l v (next l.page e) q := by
    apply checks_all hl
    intro i hi
    have hn : jump l.page (next l.page e) i ≠ e := by
      have he := hs.first i hi
      rw [Nat.add_comm,jump_add,jump_one] at he
      exact he
    rw [hv,Pi.single_eq_of_ne (fun h => hn ((pick l.page).injective h))]
  intro he
  have hb := hs.back
  rw [add_comm,jump_add,jump_one] at hb
  rw [add_comm,gain_add,gain_one,jump_one] at he
  unfold Checks at ht
  have h₀ : v e = step l e * v (next l.page e) := by
    rw [ht,hb,←mul_assoc,he,one_mul]
  have hz := (meaning hl v e).mp h₀
  rw [hv,Pi.single_eq_same] at hz
  exact one_ne_zero hz

theorem loop_fails (hl : l.Sound g h) (hs : Loop l.page e q) (hv : v e ≠ 0) :
    ¬ Checks l v e (q+1) := by
  rw [Checks,hs.back]
  intro he
  exact loop_ne hl hs (mul_right_cancel₀ hv (he.symm.trans (one_mul _).symm))

def tail (u : Cover m) (e : T) := Peel.beginAt (next u) e (2*m)
def laps (u : Cover m) (e : T) := 2*m - tail u e

theorem clock (u : Cover m) (e : T) :
    tail u e < 2*m ∧ Loop u (jump u e (tail u e)) (2*m-tail u e-1) := by
  obtain ⟨ht,he,hs⟩ := Peel.primitive (next u) e (n:=2*m) (by simp [Line,mul_comm])
  change tail u e < 2*m at ht
  refine ⟨ht,?_,fun i hi => ?_⟩
  · rw [←jump_add,show tail u e+(2*m-tail u e-1+1) = 2*m by omega]
    exact he.symm
  · rw [←jump_add]
    exact hs _ (show tail u e < _ by omega) (by omega)

theorem bounded (u : Cover m) (e : T) : tail u e + laps u e ≤ 2*m := by
  have := (clock u e).1
  unfold laps
  omega

theorem find_failure (hl : l.Sound g h) (hv : v e ≠ 0)
    (ht : Checks l v e (tail l.page e)) :
    ¬ Checks l v (jump l.page e (tail l.page e)) (laps l.page e) := by
  obtain ⟨hb,hs⟩ := clock l.page e
  rw [show laps l.page e = 2*m-tail l.page e-1+1 by unfold laps;omega]
  exact loop_fails hl hs (mul_ne_zero_iff.mp (ht ▸ hv)).2

end Chase
end Rank2.Local
