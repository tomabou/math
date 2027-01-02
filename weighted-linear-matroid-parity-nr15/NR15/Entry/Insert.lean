import NR15.Entry.Board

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


namespace Board
variable (e : Board J g s₀ a₀) (h₁ : Letter J.top p x₁ a)
    (new₁ : Fresh J.top a₀ (ticket x₁))
include e h₁ new₁

theorem late : g.hi ≤ ticket x₁ := by rw [e.mat.hi];exact new₁.1
theorem absent : ticket x₁ ∉ g.domain :=
  fun m => new₁.2 ((e.log _).mpr ⟨new₁.1,m⟩)
theorem diff (v : i ∈ g.domain) : i ≠ ticket x₁ :=
  fun z => e.absent h₁ new₁ (z ▸ v)
theorem present (v : i ∈ insert (ticket x₁) g.domain) :
    i = ticket x₁ ∨ i ∈ g.domain ∧ i ≠ ticket x₁ :=
  (mem_insert.mp v).imp_right fun m => ⟨m,e.diff h₁ new₁ m⟩

def insertBook : Book R V A sens where
  dag := g.dag
  old := g.old
  heads := g.heads
  hue := g.hue
  color := g.color
  env := g.env
  file := store g.file (ticket x₁) (x₁,measured s₀ x₁)
  count := g.count
  domain := insert (ticket x₁) g.domain
  val := store g.val (ticket x₁) a
  window := g.window
  tiles i v z := mem_insert_of_mem (g.tiles _ v z)
  bound := by
    intro i v
    rcases mem_insert.mp v with rfl|m
    · rw [e.mat.size];exact h₁.small
    exact g.bound _ m
  code := by
    intro i v
    rcases e.present h₁ new₁ v with rfl|⟨m,t⟩
    · simp
    rw [store_other _ _ t];exact g.code _ m
  genuine := by
    intro i v l
    rcases e.present h₁ new₁ v with rfl|⟨m,t⟩
    · exact ((e.late h₁ new₁).not_gt l).elim
    rw [store_other _ _ t,store_other _ _ t];exact g.genuine _ m l
  visible := by
    intro i v l
    rcases e.present h₁ new₁ v with rfl|⟨m,t⟩
    · rw [store_same,store_same]
      change ShowAt R (cap g.hi (vec (col x₁))) a
      rw [e.mat.hi,(h₁.after new₁.1).eq];exact fun _ _ => rfl
    rw [store_other _ _ t,store_other _ _ t];exact g.visible _ m l
  live := by
    intro i v
    rcases e.present h₁ new₁ v with rfl|⟨m,t⟩
    · rw [store_same];exact h₁.live
    rw [store_other _ _ t];exact g.live _ m
  mono := by
    intro i v
    rcases e.present h₁ new₁ v with rfl|⟨m,t⟩
    · rw [store_same,store_same,e.mat.hue]
      change Only R M.hue a (kind x₁)
      rw [h₁.kind];exact h₁.pure
    rw [store_other _ _ t,store_other _ _ t];exact g.mono _ m
  below := by
    intro i v
    rcases e.present h₁ new₁ v with rfl|⟨m,t⟩
    · rw [store_same];change Short R a g.hi
      rw [e.mat.hi];exact h₁.low
    rw [store_other _ _ t];exact g.below _ m
  ending := by
    intro i v k
    rcases e.present h₁ new₁ v with rfl|⟨m,t⟩
    · rw [store_same,store_same];exact e.install h₁ new₁
    rw [store_other _ _ t,store_other _ _ t];exact g.ending _ m k
  sense := by
    intro i v l
    rcases e.present h₁ new₁ v with rfl|⟨m,t⟩
    · exact ((e.late h₁ new₁).not_gt l).elim
    rw [store_other _ _ t];exact g.sense _ m l
end Board

end Pass
end NR15.WP
