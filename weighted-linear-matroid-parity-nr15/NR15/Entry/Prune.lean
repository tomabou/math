import NR15.Entry.PairCost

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


theorem reserve_two (h : Order g s₀ i j) :
    (∑ k ∈ ((standing g s₀).erase (upper s₀ i j)).erase (lower s₀ i j), payback J idx k) +
      payback J idx (upper s₀ i j) + payback J idx (lower s₀ i j) =
      vault J g s₀ idx := by
  have t : upper s₀ i j ∈ standing g s₀ := (Chief.equiv h.fit).mp h.top
  have b : lower s₀ i j ∈ (standing g s₀).erase (upper s₀ i j) :=
    mem_erase.mpr ⟨h.start.lt.ne,(Chief.equiv h.fit).mp h.bot⟩
  rw [add_right_comm, sum_erase_add _ _ b,sum_erase_add _ _ t];rfl

theorem reserve_pay (h : Order g s₀ i j) :
    payback J idx (upper s₀ i j) + payback J idx (lower s₀ i j) ≤ vault J g s₀ idx := by
  rw [← reserve_two h];omega

theorem reserve_lost (h : Front.Returned g s₀ s₁ i j)
    (r : Retain idx idx₁) (u : ¬Chief g s₁ (upper s₀ i j)) :
    vault J g s₁ idx₁ + payback J idx (upper s₀ i j) + payback J idx (lower s₀ i j) ≤
      vault J g s₀ idx + owed J s₁ idx₁ (lower s₀ i j) := by
  have a : vault J g s₁ idx₁ =
      (∑ k ∈ (standing g s₁).erase (lower s₀ i j), payback J idx₁ k) +
        owed J s₁ idx₁ (lower s₀ i j) := by
    rw [vault,owed];split
    next z =>
      exact (sum_erase_add _ _ ((Chief.equiv h.move.finish).mp ⟨h.order.bot.mem,z⟩)).symm
    next z =>
      rw [erase_eq_of_notMem (show lower s₀ i j ∉ standing g s₁ from fun m => z ((Chief.equiv h.move.finish).mpr m).fixed),add_zero]
  have b :
      (∑ k ∈ (standing g s₁).erase (lower s₀ i j), payback J idx₁ k) ≤
      ∑ k ∈ ((standing g s₀).erase (upper s₀ i j)).erase (lower s₀ i j), payback J idx k := by
    refine le_trans (sum_le_sum fun k _ => Nat.mul_le_mul_left 3 (spare_down (J:=J) r k))
      (sum_le_sum_of_subset ?_)
    intro k y
    obtain ⟨n,w⟩ := mem_erase.mp y
    exact mem_erase.mpr ⟨n,mem_erase.mpr ⟨fun t =>
      u (t ▸ (Chief.equiv h.move.finish).mpr w),h.move.sub w⟩⟩
  rw [a,← reserve_two h.order];omega

end Pass
end NR15.WP
