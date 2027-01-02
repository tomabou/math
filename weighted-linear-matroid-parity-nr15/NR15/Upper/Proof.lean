import NR15.Upper.Execute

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


/-- On any well-formed input, the two physical stages either finish the
comparison with a justified union, or produce the first winning reply.
Both branches pay for every internal job and emitted message. -/
theorem strategy (h : Engine J g chan box tariff feed)
    (t : Front.Tree g s₀ i j a ref₀ k s₁) : Strategy J g box ρ₀ feed s₀ i j a ref₀ k s₁ := by
  induction t with
  | @leaf s i j a f k r u l =>
    intro w frames G root L e d
    obtain ⟨H,x,n,b⟩ := issue h e u d ρ₀
    exact b.bottom h l
  | @rev s i j a f k r t z u p v q ih₁ ih₂ =>
    intro w frames G root L e d
    obtain ⟨H,x,n,b⟩ := issue h e u.toStep d ρ₀
    cases y : active w.row i
    · cases z' : active w.row j
      · exact b.turn h y z' u p v q ih₁ ih₂
      exact b.anchored h (.rev u p v q) (.inr z')
    exact b.anchored h (.rev u p v q) (.inl y)
  | @fwd s i j a f k r t z u p v q ih₁ ih₂ =>
    intro w frames G root L e d
    obtain ⟨H,x,n,b⟩ := issue h e u.toStep d ρ₀
    cases y : active w.row i
    · cases z' : active w.row j
      · exact b.direct h y z' u p v q ih₁ ih₂
      exact b.anchored h (.fwd u p v q) (.inr z')
    exact b.anchored h (.fwd u p v q) (.inl y)

theorem engine (h : Engine J g chan box tariff feed)
    (e : Opened J g box w₀ (pack frames) G₀ s₀ i j root L) (ρ₀ : Rate (Front.State F X)) :
    ∃ t, Front.Returned g s₀ t i j ∧ ∀ l, Asked J g box ρ₀ feed w₀ (pack frames) G₀
      s₀ i j t root L l := by
  obtain ⟨u,t⟩ := Front.exists_tree e.order.start
  exact ⟨_,e.order.done t.advance,onOrder h t (strategy h t) e⟩

end Pass
end NR15.WP
