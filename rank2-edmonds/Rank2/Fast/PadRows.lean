import Rank2.Fast.Hit

/-! Conversion of an arbitrary row count to a dyadic product tree.
Each added or vacuous row contributes the constant polynomial one. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
variable {p q r : K[X]}
open Code

theorem one_short (c : ℕ) : Short (c+1) (1 : K[X]) :=
  short_of_degree (by simp)

variable [DecidableEq K]

theorem clean_unit (a : Fin (c+1) → K) : poly (cleaned a) ≠ 0 := by
  unfold cleaned
  split
  · rw [(one_short c).encode]
    exact one_ne_zero
  next h =>
    intro he
    exact h fun i => by rw [← coeff_poly a i, he]; simp

theorem clean_height (g : Gauge K) (a : Fin (c+1) → K) (ha : Stage.Bounded g h a) :
    Stage.Bounded g (h+2) (cleaned a) := by
  unfold cleaned
  split
  · exact ((packed_one _).vec _).mono (by omega)
  · exact ha.mono (by omega)

theorem needed (a : Fin (c+1) → K) (he : ∃ y, value a y ≠ 0) : cleaned a = a := by
  unfold cleaned
  split
  next h =>
    obtain ⟨y,hy⟩ := he
    exact (hy (by simp [value,h])).elim
  · rfl

def fixedRows (m : ℕ) (A : Fin n → Fin (c+1) → K) (i : Fin m) :=
  if h : i.val < n then cleaned (A ⟨i.val,h⟩) else vec (c+1) (1 : K[X])

def extendRow (d n c : ℕ) (i : Fin m) : Code (Source d (c+1) n) (Point (c+1)) :=
  if h : i.val < n then (atIdx .snd ⟨i.val,h⟩).seq (clean c)
  else constOne _ _

def extendRows (d n c m : ℕ) : Code (Source d (c+1) n) (Source d (c+1) m) :=
  .pair .fst (.tab (extendRow d n c))

variable {A : Fin n → Fin (c+1) → K}

theorem fixed_ne (A : Fin n → Fin (c+1) → K) (m : ℕ) : pr (fixedRows m A) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
  unfold fixedRows
  split
  · exact clean_unit _
  · rw [(one_short c).encode]; exact one_ne_zero

theorem fixed_avoid (h : n ≤ m) {x : K} (hp : (pr (fixedRows m A)).eval x ≠ 0)
    (i : Fin n) (he : ∃ y, value (A i) y ≠ 0) : value (A i) x ≠ 0 := by
  rw [pr,eval_prod] at hp
  have hx := Finset.prod_ne_zero_iff.mp hp (i.castLE h) (Finset.mem_univ _)
  simpa only [fixedRows,Fin.val_castLE,i.isLt,↓reduceDIte,Fin.eta,needed _ he,eval_poly] using hx

def rowW (c : ℕ) := 7*(c+1)+7

theorem extend_ok_rows (z : Fin d → K)
    (ha : ∀ i j, height g (A i j) ≤ h) (m : ℕ) :
    Meets ((extendRows d n c m).run (height g) (z,A)) (z,fixedRows m A) (m*rowW c) 2 ∧
      ∀ i j, height g (fixedRows m A i j) ≤ h+2 := by
  let x : Source d (c+1) n K := (z,A)
  have h₁ : Meets ((Code.fst : Code (Source d (c+1) n) _).run (height g) x) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd : Code (Source d (c+1) n) _).run (height g) x) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hr (i : Fin m) : Meets ((extendRow d n c i).run (height g) x)
      (fixedRows m A i) (7*(c+1)+5) 2 ∧ Stage.Bounded g (h+2) (fixedRows m A i) := by
    unfold extendRow fixedRows
    split
    next hh =>
      exact ⟨(seq_meets (atIdx_meets ⟨i.val,hh⟩ h₂)
        (clean_ok g (A ⟨i.val,hh⟩))).weaken (by omega) (by omega),clean_height _ _ (ha _)⟩
    · exact ⟨(constOne_ok _ _ _).weaken (by omega) le_rfl,((packed_one _).vec _).mono (by omega)⟩
  have hw := pair_meets h₁ (Code.tab_meets fun i => (hr i).1)
  rw [Fintype.card_fin,zero_add] at hw
  exact ⟨hw,fun i => (hr i).2⟩

end Rank2.Fast

