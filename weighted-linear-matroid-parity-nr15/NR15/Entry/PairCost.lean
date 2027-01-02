import NR15.Entry.Funds
import NR15.Upper.Proof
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

open Line
namespace Pass
open Back (Film idOf ink key anchor active Carries ClearFilm Warm Settings Index Ready Shape reserve)
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Front.Job F)}
  {tariff : Rate (Back.State F X)}
variable {s₂ s₃ s₄ : Front.State F X} {result : Measure.Answer F}
  {ρ₀ : Rate (Front.State F X)} {m₀ m₁ : Msg F} {G₀ G₁ G₂ G₃ : Finset ℕ}
  {stack stack₁ stack₂ : Back.Context F} {u₃ : Y}
variable {via : CacheChan F Z} {z₀ z₁ z₂ : Z × Hub F}
  {mask₀ mask₁ : Caps → Prop} {seat : ℕ → Z × Hub F}
open Front (Book Fit Chief Query Step Sync Advance Order Tree Group Process Sent InClass
  minId upper lower standing childJobs trial jobs give refund ask proc connect repeatJob finish
  endCall nextCall labor allowance advanceSkip)
open Measure (row reverse trim secondVal)

variable {feed : Feed F X Z} {r₂ r₃ : Reply F}
  {fr : Back.Frame F} {b₀ b₁ b₂ : List (Back.Job F)}
  {e₀ e₁ e₂ : Back.State F X} {z₃ z₄ : StageB F X Z × Hub F}
variable {frames frames₁ frames₂ : List (Back.Frame F)}
  {l₃ l₄ : List (Front.Job F)}
variable {act₁ act₂ : Action F} {f₃ f₄ f₅ : Film F} {i₀ i₁ i₂ i₃ k₀ k₁ k₂ k₃ : ℕ}
open Measure (coeff split cut child left)
open Back (fed)
variable {fr₀ fr₁ : Back.Frame F}

variable {lim₀ lim₁ : ℕ} {st₀ : Back.Context F}
open Front (Direct Turn Protect remember)

open Issued (turned forward)

variable {g₀ g₁ g₂ : Book R V A sens}
open Front (fresh assign limit work save cell measured register keyAt)
open Log (Fresh)


def deposits (J : Zone D₀ X) (l : Log F) (idx : Index F) (i j : ℕ) :=
  deposit J l idx i + deposit J l idx j

theorem combo_le (J : Zone D₀ X) (idx : Index F) (i j : ℕ) :
    combo J idx i j ≤ spare J idx i ∧ combo J idx i j ≤ spare J idx j := by
  unfold combo
  split
  next e =>
    obtain ⟨x,y,z,w,t⟩ := e
    rw [spare,spare,ite_eq_left ⟨x,z⟩,ite_eq_left ⟨y,w⟩,fee_eq t]
    exact ⟨le_rfl,le_rfl⟩
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem tickets_swap (J : Zone D₀ X) (idx : Index F) (i j : ℕ) :
    tickets J idx i j = tickets J idx j i := by
  have e : combo J idx i j = combo J idx j i := by
    unfold combo
    by_cases h : M.ink i = M.ink j
    · rw [fee_eq h];split_ifs <;> grind
    split_ifs <;> grind
  unfold tickets;rw [e];omega

theorem paid_pair (J : Zone D₀ X) (l : Log F) (idx : Index F) (s : Front.State F X)
    (i j : ℕ) (x : Fresh J.top l i → minId s i = i)
    (y : Fresh J.top l j → minId s j = j) :
    tickets J idx (minId s i) (minId s j) + deposits J l idx i j ≤
      payback J idx (minId s i) + payback J idx (minId s j) + Line.fare J.top l i j := by
  have a := combo_le J idx (minId s i) (minId s j)
  unfold deposits deposit payback tickets
  by_cases u : Fresh J.top l i
  · rw [x u] at a ⊢
    have e : spare J idx i ≤ J.top.fee i := by unfold spare;split <;> [exact le_rfl;omega]
    rw [ite_eq_left u]
    by_cases v : Fresh J.top l j
    · have t : spare J idx j ≤ J.top.fee j := by unfold spare;split <;> [exact le_rfl;omega]
      rw [y v] at a ⊢
      rw [ite_eq_left v,Line.fare,firstPay,firstPay,ite_eq_left u,ite_eq_left v]
      have b : combo J idx i j ≤ bonus J.top l i j := by
        unfold combo bonus;split
        next h => rw [ite_eq_left ⟨u,v,h.2.2.2.2⟩];exact le_rfl
        omega
      omega
    rw [ite_eq_right v,fare_old v,firstPay,ite_eq_left u];omega
  rw [ite_eq_right u]
  by_cases v : Fresh J.top l j
  · have t : spare J idx j ≤ J.top.fee j := by unfold spare;split <;> [exact le_rfl;omega]
    rw [y v] at a ⊢
    rw [ite_eq_left v,fare_symm,fare_old u,firstPay,ite_eq_left v];omega
  rw [ite_eq_right v];omega

theorem paid_stakes (e : Order g s₀ i j)
    (x : Fresh J.top a₀ i → minId s₀ i = i)
    (y : Fresh J.top a₀ j → minId s₀ j = j) :
    stakes J idx s₀ i j + deposits J a₀ idx i j ≤
      payback J idx (upper s₀ i j) + payback J idx (lower s₀ i j) + Line.fare J.top a₀ i j := by
  unfold stakes
  have p := paid_pair J a₀ idx s₀ i j x y
  rcases e.orient with h|h <;> rw [h.1,h.2]
  · exact p
  rw [tickets_swap,Nat.add_comm (payback _ _ _)];exact p

end Pass
end NR15.WP
