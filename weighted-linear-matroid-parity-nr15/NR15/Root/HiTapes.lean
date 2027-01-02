import NR15.Root.HiBand
import NR53.TraceColor

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

open NR15.Ridge
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
variable {r d : ℕ}


open NR53.Wedge NR53.Skew NR53.Wedge.Spin NR53.Phys.Reader NR53.Phys.Reader.Collect
variable [NeZero n] {I : Set ℕ} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
local notation "H" => Old.pin n f
local notation "D" => Old.delta n f
local notation "A" => Old.advance n f

variable {b₀ : F} {h : Proper n f}

variable {π σ ρ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {θ : Bool}

theorem taped_in (t₀ : Taped (orderTag n f).Known θ a α π ρ σ Y A₀)
    (d₀ : a ≤ k) (d₁ : k < a + α.nodes) {i : Fin n} (m : i ∉ P k) :
    (orderTag n f).col k i = 0 := by
  induction t₀ with
  | void | pair => simp [Spin.Structure.nodes] at d₁;omega
  | @merge o γ η _ _ _ _ _ _ _ _ _ _ x y =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d₁
    rcases lt_or_ge k (o+γ.nodes) with h|h
    · exact x d₀ h
    exact y h d₁
  | @raise o γ _ _ _ _ _ _ j v h _ _ _ held u _ _ g _ _ e x =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d₁
    rcases (Nat.le_of_lt_succ d₁).eq_or_lt with rfl|b
    · rw [e.row]
      exact g _ (mt (e.area i).mpr m)
    exact x d₀ b
  | adjust _ _ _ x => exact x d₀ d₁

def Colored (n : ℕ) [NeZero n] (f : Replace.Packet F) (d : ℕ) :=
  ∀ k < f.1, ∀ i : Fin n, Old.delta n f k i ≠ 0 → (i.val < d ↔ (Old.pin n f k).val < d)

theorem taped (t₀ : Taped (orderTag n f).Known θ 0 α π ρ σ Y A₀)
    (size : U = α.nodes) (z : Marked n f U) :
    Proper n f ∧ ∀ k < U, ∀ i : Fin n, D k i ≠ 0 → σ (H k) = σ i := by
  have w (k) (e : k < U) : k < 0 + α.nodes := by rwa [Nat.zero_add,← size]
  have q (k) (e : k < U) : (orderTag n f).col k (H k) = 1 ∧
      ∀ i : Fin n, D k i ≠ 0 → σ (H k) = σ i := by
    obtain ⟨j,_,h,c,g⟩ := t₀.colors (Nat.zero_le k) (w k e)
    have u : H k = j := Fin.ext ((known z e).2.symm.trans h)
    rw [Old.delta,u]
    exact ⟨c,fun i e => (g i (Old.column_active e c)).2⟩
  refine ⟨⟨z,fun k e => Old.column_off (q k e).1,?_⟩,fun k e => (q k e).2⟩
  intro k e i g
  by_contra m
  exact Old.column_active g (q k e).1 (taped_in t₀ (Nat.zero_le _) (w k e) m)

theorem offset (a₀ : Marked n f U) (e : k < U) (i : Fin n) :
    D k i = (item f k i.val).2.2 := by
  have p := (known a₀ e).2
  have v : (orderTag n f).col k i = f.2.2 k i.val := rectangle_in _ e i.isLt
  rw [Old.delta,Wedge.offset,v]
  simp [axis,Pi.single_apply,item,p,eq_comm,Fin.val_inj]

theorem Passage.shift (c : Passage n f g I) (a₀ : Proper n f) (a₁ : Proper n g)
    (e : k < U) (w : k ∈ I) : A k = Old.advance n g k := by
  have v := e.trans_eq c.len
  obtain ⟨m,b⟩ := known a₀.marked e
  have p : H k = Old.pin n g k := Fin.ext (b.symm.trans
    ((congrArg Prod.fst (c.identical k w _ m)).trans (known a₁.marked v).2))
  apply axes
  intro i
  rw [advance_axis,advance_axis,p]
  by_cases d : i ∈ P k
  · rw [offset a₀.marked e,offset a₁.marked v,c.identical k w _ d]
  have z : D k i = 0 := Classical.byContradiction (fun h => d (a₀.active k e _ h))
  rw [c.group _ e] at d
  have y : Old.delta n g k i = 0 := Classical.byContradiction (fun h => d (a₁.active k v _ h))
  rw [z,y]

end Logbook
end NR15.Root.High
