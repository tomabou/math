import Rank2.OnlineLocal.Sum
import Rank2.Reach.Border

/-! Cubic budget for the small local reachability oracle. Matrix
products here explicitly use three nested loops. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix Unit (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) Unit K} {x y : Fin m → K}
local notation "T" => Line m
open Internal
open Code Elim
variable {G b h n p t r v : ℕ} [DecidableEq K] {g : Gauge K}
  {z : Fin d → K} {P Q : ℕ[X]}

def dim (m : ℕ) := 4*width m

theorem size_pos (m) : 0 < dim m := by unfold dim width; omega
theorem size_m (m) : m ≤ dim m := by unfold dim width; omega
theorem size_line (m) : Fintype.card (Line m) ≤ dim m := by rw [line_size]; unfold dim width; omega
theorem size_side (m) : side m ≤ dim m := by unfold side dim width; omega
theorem size_fin (m) : Fintype.card (Fin (side m)) ≤ dim m := by rw [Fintype.card_fin]; exact size_side m
theorem size_unit (m) : Fintype.card Unit ≤ dim m := by simp; exact size_pos m

def Big (m w : ℕ) := 100*(dim m)^3 ≤ w

omit [DecidableEq K] in
theorem thin (hw : Big m w) : 100*(dim m*dim m) ≤ w :=
  (Nat.mul_le_mul_left _ (show dim m * dim m ≤ dim m ^ 3 by
    rw [← sq]; exact Nat.pow_le_pow_right (size_pos _) (by decide))).trans hw

theorem linear (hw : Big m w) : 100*dim m ≤ w :=
  (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (size_pos m))).trans (thin hw)

theorem large (hw : Big m w) : 100 ≤ w := by
  have := linear hw
  have := size_pos m
  omega

theorem area (hw : Big m w) {i j : ℕ} (hi : i ≤ dim m) (hj : j ≤ dim m) (hv : v ≤ 9) :
    matCost i j v ≤ w := by
  have := thin hw
  exact (Merge.area_bound (size_pos m) (Or.inl ⟨hi,hj⟩) le_rfl hv).trans (by omega)

theorem square (hw : Big m w) (i : ℕ) (hi : i ≤ dim m) :
    i * (dim m * 10 + 6) ≤ w := by
  have hh := Nat.mul_le_mul hi (le_refl (dim m*10+6))
  have h₁ := thin hw
  have h₂ := linear hw
  ring_nf at hh h₁ h₂ ⊢
  omega

variable {S : Type} [Fintype I] [Fintype J] [Fintype S] [Online.Address S] {W : Wire} {a : W K}

def dot : Code (Both (Mat I S) (Mat S J)) (Mat I J) :=
  .matrix fun i j => .fixedSum fun k => .mul (.get .fst i k) (.get .snd k j)

def dotH (m b h : ℕ) := b+h+dim m*(b+h+6)+2

theorem dot_ok {L : Matrix I S K} {R : Matrix S J K} (hw : Big m w)
    (hi : Fintype.card I ≤ dim m) (hs : Fintype.card S ≤ dim m)
    (hj : Fintype.card J ≤ dim m) (hl : Small g b L) (hr : Small g h R) :
    Cost g dot (L,R) (L*R) w (dotH m b h) := by
  have h₁ := Cost.fst (B:=Mat I S) (D:=Mat S J) (g:=g) (h:=b) hl R
  have h₂ := Cost.snd (A:=Mat I S) (B:=Mat S J) (g:=g) (h:=h) L hr
  have hc : Cost g dot (L,R) (L*R) (matCost (Fintype.card I) (Fintype.card J)
      (Fintype.card S*10+1)) (Fintype.card S*(b+h+3+3)+2) :=
    Cost.matrix fun i j => Cost.fixedSum fun k => (h₁.cell i k).mul (h₂.cell k j)
  refine hc.weaken ?_ ?_
  · unfold matCost Big at *
    calc
      _ ≤ dim m * (dim m * (dim m * 10 + 1 + 2) + 2) := by gcongr
      _ ≤ _ := by
        have h₀ := Nat.pow_le_pow_right (size_pos m) (show 2 ≤ 3 by decide)
        have h₃ := Nat.le_self_pow (by decide : 3 ≠ 0) (dim m)
        ring_nf at hw h₀ h₃ ⊢; omega
  · unfold dotH
    rw [show b+h+3+3=b+h+6 by omega]
    have := Nat.mul_le_mul_right (b+h+6) hs
    omega

def times (p : Code W (Mat I S)) (q : Code W (Mat S J)) := Code.call dot p q

theorem times_ok {L : Matrix I S K} {R : Matrix S J K}
    {p : Code W (Mat I S)} {q : Code W (Mat S J)} (hw : Big m w)
    (hi : Fintype.card I ≤ dim m) (hs : Fintype.card S ≤ dim m)
    (hj : Fintype.card J ≤ dim m) (hl : Cost g p a L v b) (hr : Cost g q a R t h) :
    Cost g (times p q) a (L*R) (v+t+w) (dotH m b h) := by
  have hu := hl.call hr (dot_ok hw hi hs hj hl.low hr.low)
  exact hu.weaken le_rfl (by unfold dotH; omega)

def diag (m : ℕ) : Code (Point m) (Mat (Line m) (Line m)) :=
  .matrix fun i j => if i = j then .atIdx .arg i.1 else .lit false

theorem diag_ok (hw : Big m w) (hx : Stage.Bounded g h x) :
    Cost g (diag m) x (scales x) w (h+2) := by
  refine Cost.weaken (Cost.matrix (w:=2) (fun i j => ?_))
    (area hw (size_line m) (size_line m) (by decide)) le_rfl
  rw [scales,Matrix.diagonal_apply]
  split
  · exact ((Cost.arg (show Low g h (Point m) x from hx)).get i.1).weaken le_rfl (by omega)
  · exact (Cost.lit g (A:=Point m) x false).weaken (by decide) (by omega)

end Rank2.Reach
