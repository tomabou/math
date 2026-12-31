import Rank2.Union.Ratio
import Rank2.Internal.Price

/-! Global bounds obtained from the within-component ratio estimates. -/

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
namespace Flat
variable {H H' : Flat m K} {t : Ends m} {d : Change m} {a b i j : Line m}
    {g : Gauge K} {h : ℕ}

def unit (m : ℕ) (K : Type) [Field K] : Flat m K :=
  ⟨⟨id,Finset.univ⟩,fun _ => 1⟩

theorem unit_valid : (unit m K).Valid := by
  constructor <;> simp [unit]

theorem unit_in (v : T → K) : (unit m K).In v := by intro i; simp [unit]

theorem unit_width (g : Gauge K) (h : ℕ) : (unit m K).Width g h := by
  intro a ha b hb _
  have he : 1 ≤ ((unit m K).toRoute.fiber ((unit m K).root a)).card :=
    Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right (h+5) he) _)
  simp only [unit,one_div,inv_one,Nat.one_mul]
  have := height_one g
  omega

def cap (m h : ℕ) := 2*m*(h+5)+2

theorem Width.low (hH : H.Valid) (hw : H.Width g h) (a : T) :
    height g (H.wt a) ≤ cap m h := by
  by_cases ha : a ∈ H.live
  · have hr := hH.anchor ha
    have hu := hw _ ha _ (Finset.mem_filter.mp hr).1 (hH.up _ ha).symm
    rw [hH.one _ ha,div_one] at hu
    have he := Finset.card_le_univ (H.toRoute.fiber (H.root a))
    rw [show Fintype.card T = 2*m by simp [Line,mul_comm]] at he
    exact (le_trans (Nat.le_add_right ..) hu).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ he) _)
  · rw [hH.dead ha]
    exact (height_zero g).trans (Nat.le_add_left ..)

def tax (m h : ℕ) := 4*cap m h + h + 15

theorem ticket (m h : ℕ) : cap m h ≤ tax m h ∧ h ≤ tax m h ∧ 2 ≤ tax m h :=
  by unfold tax; omega

theorem Valid.count (hH : H.Valid) (hp : H.Picked t c d) :
    (H.applyChange t c d).toRoute.roots.card + 1 = H.toRoute.roots.card := by
  rw [applyChange,hp.step.roots hH]
  exact Finset.card_erase_add_one hp.step.root

theorem unit_count (m : ℕ) (K : Type) [Field K] :
    (unit m K).toRoute.roots.card = 2*m := by simp [unit,Route.roots,Line,mul_comm]
end Flat
end Rank2.Local
