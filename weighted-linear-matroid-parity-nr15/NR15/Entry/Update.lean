import NR15.Entry.Insert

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
local notation "g⁺" => insertBook e h₁ new₁
local notation "a⁺" => a₀.push J.top x₁
local notation "s⁺" => assign s₀ x₁

theorem extendsBook : Extends g g⁺ :=
  ⟨subset_insert ..,rfl,fun i m => store_other _ _ (e.diff h₁ new₁ m),
    fun i m => congrArg (fun (d : Front.Slot F) => name d.1)
      (store_other _ _ (e.diff h₁ new₁ m))⟩
theorem file_old (m : i ∈ g.domain) : g⁺.file i = g.file i :=
  store_other _ _ (e.diff h₁ new₁ m)
theorem file_new : g⁺.file (ticket x₁) = (x₁,measured s₀ x₁) := store_same ..
theorem val_new : g⁺.val (ticket x₁) = a := store_same ..
theorem tag_new : g⁺.tag (ticket x₁) = name x₁ := by rw [Book.tag,e.file_new h₁ new₁]

theorem insertMatch : Match J g⁺ := by
  have m := e.mat
  refine ⟨⟨m.shape.mode,?_,m.shape.seen⟩,⟨?_⟩,?_,m.hue,m.col,?_,m.old,m.size⟩
  · intro i v r
    rw [e.file_old h₁ new₁ (g.tiles _ v r)]
    exact m.shape.equal _ v r
  · intro i v l
    rcases e.present h₁ new₁ v with rfl|⟨u,_⟩
    · rw [e.file_new h₁ new₁,e.val_new h₁ new₁]
      change Back.Shown (col x₁) g.hi a
      rw [m.hi];exact h₁.after new₁.1
    rw [e.file_old h₁ new₁ u,(e.extendsBook h₁ new₁).val _ u]
    exact m.ready.shown _ u l
  · funext i
    by_cases t : i = ticket x₁
    · rw [t,Book.ink,e.file_new h₁ new₁];exact h₁.kind
    change kind (store g.file (ticket x₁) (x₁,measured s₀ x₁) i).1 = _
    rw [store_other _ _ t];exact congrFun m.ink _
  intro i v
  rcases e.present h₁ new₁ v with rfl|⟨u,_⟩
  · exact (e.tag_new h₁ new₁).trans h₁.named
  exact ((e.extendsBook h₁ new₁).tag _ u).trans (m.tag _ u)

theorem newFixed : minId s₀ (ticket x₁) = ticket x₁ :=
  e.fit.spare _ (e.mat.size.symm ▸ h₁.small) (e.absent h₁ new₁)

omit e h₁ new₁ in
theorem unchanged (s : Front.State F X) (x : Head F) :
    minId (assign s x) = minId s := by unfold assign;split <;> rfl

theorem insertFit : Fit g⁺ s⁺ := by
  have f := e.fit
  rw [assign,ite_eq_left ((e.fresh_iff h₁.small rfl).mpr new₁)]
  refine ⟨f.mode,?_,f.sure,?_,?_,f.roots⟩
  · change store (Front.cell s₀) (ticket x₁) (x₁,measured s₀ x₁) = _
    rw [f.table];rfl
  · intro i v
    rcases mem_insert.mp v with rfl|u
    · change minId s₀ (ticket x₁) ∈ insert (ticket x₁) g.domain
      rw [e.newFixed h₁ new₁];exact mem_insert_self ..
    exact mem_insert_of_mem (f.present _ u)
  exact fun i y t => f.spare i y (fun m => t (mem_insert_of_mem m))
end Board

end Pass
end NR15.WP
