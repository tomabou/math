import NR15.Root.HiPress

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pier

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
  {a₀ : Body F} {r p : ℕ} {J K : Selection p} {S T : Selection r}

open NR15.Root.High.Glide

theorem total_volume {x : Digit.Frame F} (a : Digit.Stored t.array.matrix t.charge (t.read x) x) :
    Mouth.mass (scale t x j) (Set.univ : Set (Fin (Digit.width x))) ≤ 10*wide t*t.rows := by
  let n := Digit.width x
  have u : ∑ i : Fin n, (if i.val < Digit.height x then wide t else 0) ≤ Digit.height x * wide t := by
    rw [←sum_filter,sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    let b := (univ : Finset (Fin n)).filter (fun i => i.val < Digit.height x)
    have y : b.image Fin.val ⊆ range (Digit.height x) := by
      intro k h
      obtain ⟨i,e,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (mem_filter.mp e).2
    have z := card_le_card y
    rw [card_image_of_injective _ Fin.val_injective,card_range] at z
    exact z
  have q (i : Fin (Digit.width x)) : Balance.val (scale t x j) i =
      (if i.val < Digit.height x then wide t else 0) + 2*high t := by
    simp only [Balance.val,Mouth.value,Glide.scale]
    by_cases h : i.val < Digit.height x <;> simp only [h,ite_true,ite_false,zero_add] <;> rfl
  rw [←Balance.total_flag,Balance.total]
  simp only [Balance.flag,Set.mem_univ,ite_true,mul_one,q]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have a₁ := Nat.mul_le_mul_right (wide t) a.rows
  have a₂ := Nat.mul_le_mul_right (2*high t) a.span
  have z : 2*(t.pairs+t.rows)*(2*high t) ≤ 8*wide t*t.rows := by
    have d := Nat.mul_le_mul_left (t.pairs+t.rows) (show t.rows+1 ≤ 2*t.rows from by
      have := t.bounds;omega)
    unfold Root.High.high Root.High.wide
    nlinarith
  change Digit.height x * wide t ≤ 2*t.rows*wide t at a₁
  change Digit.width x * (2*high t) ≤ 2*(t.pairs+t.rows)*(2*high t) at a₂
  dsimp only [n] at u
  linarith only [u,a₁,a₂,z]


def life (t : Digit.Stage F) (j : ℕ) := min (16*threshold t j) (high t)

theorem smaller (a : Digit.Stored t.array.matrix t.charge (t.read s) s)
    (w : Meter.tall (scale t s j) (16*threshold t j) (poles s)) :
    Meter.tall (scale t s j) (life t j) (poles s) := by
  unfold life
  rcases le_total (16*threshold t j) (high t) with r|r
  · rwa [min_eq_left r]
  have v : 5*t.rows ≤ threshold t j := by unfold Root.High.high at r;omega
  have y : 10*wide t*t.rows ≤ 2*wide t*threshold t j := by
    rw [mul_assoc]
    exact (show 10*(wide t*t.rows) = 2*wide t*(5*t.rows) by ring).le.trans (Nat.mul_le_mul_left _ v)
  have p := (total_volume (j:=j) a).trans y
  have z (C : Set (Fin (Digit.width s))) : Meter.mark (scale t s j) C = 0 :=
    ite_eq_right (not_lt_of_ge ((Mouth.monotone (Set.subset_univ C)).trans p))
  intro i
  simp [Meter.value,Meter.bill,z]

theorem within (a : Digit.Stored t.array.matrix t.charge (t.read s) s) :
    Mouth.mass (scale t s j) (Set.univ : Set (Fin (Digit.width s))) ≤ (wide t)^2 := by
  apply (total_volume a).trans
  rw [sq,show 10*wide t*t.rows = wide t*(10*t.rows) by ring]
  exact Nat.mul_le_mul_left _ (by unfold Root.High.wide;omega)


end NR15.Pier
