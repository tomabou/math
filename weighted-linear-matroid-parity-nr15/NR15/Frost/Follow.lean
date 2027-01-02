import NR15.Frost.Pay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}
variable {T : ι → ℝ} {f₀ : ι → Mem Bool} {c₀ c₁ : Cache F} {t₀ : ℝ}
variable {u₀' u₁' : Dawn.Pack F} {p₀ p₁ : Pack F}


def last (z : Cabinet F) := z.1.1.2.2.2

theorem follow (h : Run.Walk Dawn.Step u₀' u₁' t₀ k) (v : Sees u₀' p₀) :
    ∃ p₁, Run.Walk Step p₀ p₁ t₀ k ∧ Sees u₁' p₁ ∧ last u₁'.1.1 = last u₀'.1.1 := by
  induction h generalizing p₀ with
  | nil => exact ⟨_,.nil _,v,rfl⟩
  | @cons x y z t c j u _ ih =>
    obtain ⟨a,b⟩ := v.step u
    obtain ⟨s,m,p,h⟩ := ih b
    exact ⟨_,.cons a m,p,h.trans (by rw [u.1]; rfl)⟩

theorem complete (h : Run.Stopped Dawn.Step Dawn.more (u₀',leftTime u₀'.1.1) u₁' t₀)
    (v : Sees u₀' p₀) :
    ∃ p₁, Completed p₀ p₁ t₀ ∧ Sees u₁' p₁ ∧ last u₁'.1.1 = last u₀'.1.1 := by
  obtain ⟨k,b,d,r,w,g⟩ := h
  obtain ⟨s,o,m,e⟩ := follow d v
  have t : leftTime u₀'.1.1 = leftTime p₀.1.1.1 := by unfold leftTime;rw [v.1.pair.front]
  exact ⟨_,⟨k,b,o,le_trans r t.le,m.observed.symm.trans w,g⟩,m,e⟩


end NR15.Frost
