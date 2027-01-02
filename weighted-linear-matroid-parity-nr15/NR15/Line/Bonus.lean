import NR15.Line.Room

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

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}

theorem Saved.no_charge (s : Saved J p a₀ f₀ a) :
    idOf f₀ < J.top.cut ∨ idOf f₀ ∈ a₀.used := by
  rcases s.keep with h|h|h
  · exact .inl (h.trans_le J.ordered)
  · exact .inr h
  exact .inl (s.direct h.lazy).1

theorem lift_old (h : i < J.top.cut ∨ i ∈ a₀.used) :
    liftFee J a₀ i = 0 := by
  rcases h with h|h
  · exact ite_eq_right h.not_ge
  simp [liftFee,firstPay,bonus_free (D₀:=D₀) (.inl h)]

theorem extra_old (h : i < J.top.cut ∨ i ∈ a₀.used) :
    extra J a₀ i j = liftFee J a₀ j := by
  rw [extra,lift_old h,zero_add]
  rcases h with h|h
  · simp [liftBonus,h.not_ge]
  simp [liftBonus,bonus,bonus_free (D₀:=D₀) (.inl h)]

theorem extra_symm (J : Zone D₀ X) (s : Log F) (i j : ℕ) :
    extra J s i j = extra J s j i := by
  rw [extra,extra,add_comm (liftFee J s i)]
  have v := fare_symm D₀ s i j
  rw [fare,fare,add_comm (firstPay D₀ s i)] at v
  rw [liftBonus,liftBonus,Nat.add_left_cancel v];split_ifs <;> grind

theorem lift_le (J : Zone D₀ X) (s : Log F) (i) :
    liftFee J s i ≤ 2*D₀.fee i := by unfold liftFee firstPay;split_ifs <;> omega

theorem lift_mono (v : a₀.Rises a₁) (J : Zone D₀ X) (i : ℕ) :
    liftFee J a₁ i ≤ liftFee J a₀ i := by
  unfold liftFee firstPay
  by_cases h : Log.Fresh D₀ a₁ i
  · have t : Log.Fresh D₀ a₀ i := ⟨h.1,fun x => h.2 (v.sub x)⟩
    simp [h,t]
  simp [h]

theorem lift_saved (s : Saved J p a₀ f₀ a) : liftFee J a₀ (idOf f₀) = 0 :=
  lift_old s.no_charge

theorem extra_le (a : J.top.cut ≤ i) (b : J.top.cut ≤ j) :
    extra J a₀ i j ≤ 2*D₀.fee i + 2*D₀.fee j +
      (if M.ink i = M.ink j then D₀.fee i else 0) := by
  refine Nat.add_le_add (Nat.add_le_add (lift_le ..) (lift_le ..)) ?_
  simp only [liftBonus,a,b,and_self,ite_true,bonus]
  split_ifs <;> grind

theorem extra_of_saved (s : Saved J p a₀ f₀ a) :
    extra J a₀ i (idOf f₀) = liftFee J a₀ i := by
  rw [extra_symm];exact extra_old s.no_charge

end Line
end NR15.WP
