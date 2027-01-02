import NR15.Back.Instruction

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Back
open Front (Book Fit Chief Query Step Sync)
variable {g : Book R V A sens} {s₀ s₁ s₂ : Front.State F X}
  {r₂ : Reply F} {test₀ : Measure.Answer F} {z₀ z₁ z₂ : Z × Hub F}
  {m₀ m₁ : Msg F} {base₀ : ℕ}
variable {f₀ f₁ f₂ : Film F}
variable {cfg₀ : Settings F X} {idx idx₁ idx₂ : Index F} {pin : Union.Pin} {ac : Request F} {sc : Scan F X}
variable {b₀ b₁ b₂ : State F X} {j₀ j₁ : Job F} {l₀ l₁ l₂ : List (Job F)}
  {book : List (Frame F)} {fr : Frame F} {hot₀ : Shape F} {w₀ : Word F X} {π : Queue F}
  {tariff : Rate (State F X)}

set_option maxHeartbeats 800000
theorem fixed_input : Fixed F (fun z : Word F X => exactInput (st z) (item z)) := by
  circuit

theorem fixed_shortcut : Fixed F (fun z : Word F X => shortcut (st z) (item z)) := by
  circuit

theorem fixed_replace : Fixed F (fun z : Word F X => replace (st z) (item z) (rest z)) := by
  unfold replace;dsimp only;circuit

theorem fixed_cutLeft : Fixed F (fun z : Word F X => cutLeft (st z) (item z) (rest z)) := by
  unfold cutLeft;dsimp only;circuit

theorem fixed_cutRight : Fixed F (fun z : Word F X × Film F =>
      cutRight (st z.1) (item z.1) (rest z.1) z.2
        (spent (exactInput (st z.1) (item z.1)) / (st z.1).1.speed)) := by
  unfold cutRight;dsimp only;circuit

theorem quick_right : Quick F (fun z : Word F X => spent (exactInput (st z) (item z))) right :=
  quick_delta.use fixed_input fixed_cutRight

theorem quick_branch : Quick F (charge (F:=F) (X:=X)) branch :=
  Quick.choice fixed_shortcut (Quick.fixed (fun _ => 0) fixed_replace)
    (Quick.choice (show Fixed F (fun z : Word F X => rev (item z)) by circuit)
      (Quick.fixed (fun _ => 0) fixed_cutLeft) quick_right)

theorem branch_guard (z : Word F X) :
    (branch z).1.1.1.1 = (st z).1 ∧
    (branch z).1.2 = charge z / (st z).1.speed ∧
    charge z ≤ maxRow (st z).1.total := by
  have h : spent (exactInput (st z) (item z)) ≤ maxRow (st z).1.total := by
    unfold spent;split
    · exact Nat.zero_le _
    exact side_le _ _
  unfold branch charge
  split
  · unfold replace;dsimp only; split_ifs <;> exact ⟨rfl,(Nat.zero_div _).symm,Nat.zero_le _⟩
  split
  · unfold cutLeft;dsimp only; split_ifs <;> exact ⟨rfl,(Nat.zero_div _).symm,Nat.zero_le _⟩
  unfold right cutRight;dsimp only; split_ifs <;> exact ⟨rfl,rfl,h⟩

end Back
end NR15.WP
