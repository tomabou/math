import NR15.Entry.Update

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

theorem insertBoard : Board J g⁺ s⁺ a⁺ := by
  refine ⟨e.insertMatch h₁ new₁,e.insertFit h₁ new₁,?_,?_,?_⟩
  · intro i
    rw [Log.pushed,e.log]
    change _ ↔ _ ∧ i ∈ insert (ticket x₁) g.domain
    rw [mem_insert];tauto
  · intro i t
    rw [Log.push,ite_eq_left new₁] at t ⊢
    change col (g⁺.file i).1 = store a₀.data (ticket x₁) (col x₁) i
    rcases mem_insert.mp t with rfl|u
    · rw [store_same,e.file_new h₁ new₁]
    have v := ((e.log _).mp u).2
    rw [store_other _ _ (e.diff h₁ new₁ v),e.file_old h₁ new₁ v,e.copy _ u]
  intro i v l t
  have r := not_or.mp (mt mem_insert.mpr t)
  change name (store g.file (ticket x₁) (x₁,measured s₀ x₁) i).1 = _
  rw [store_other _ _ r.1]
  exact e.zero _ v l r.2

theorem insertSync (y : Sync g s₀ p) : Sync g⁺ s⁺ p := by
  have r := e.extendsBook h₁ new₁
  refine ⟨e.insertFit h₁ new₁,?_,?_⟩
  · intro i m
    rcases mem_insert.mp m with rfl|u
    · rw [e.tag_new h₁ new₁,e.val_new h₁ new₁];exact h₁.agree
    rw [r.tag _ u,r.val _ u];exact y.named _ u
  intro i m
  rw [unchanged]
  rcases mem_insert.mp m with rfl|u
  · rw [e.newFixed h₁ new₁]
  rw [r.tag _ u,r.tag _ (e.fit.present _ u)];exact y.equal _ u
end Board

structure Change (J : Zone D₀ X) (g g' : Book R V A sens) (p : Atlas R V A)
    (s : Front.State F X) (l : Log F) (x : Head F) (a : Col F) : Prop
    extends Extends g g' where
  board : Board J g' (assign s x) (l.push J.top x)
  sync : Sync g' (assign s x) p
  key : ticket x ∈ g'.domain
  read : g'.val (ticket x) = a
  exact_dom : g'.domain = insert (ticket x) g.domain

theorem Board.add (e : Board J g s₀ a₀) (y : Sync g s₀ p) (h : Letter J.top p x₁ a)
    (v : a₀.Same x₁) : ∃ g', Change J g g' p s₀ a₀ x₁ a := by
  by_cases r : Fresh J.top a₀ (ticket x₁)
  · exact ⟨_,e.extendsBook h r,e.insertBoard h r,e.insertSync h r y,mem_insert_self ..,
      e.val_new h r,rfl⟩
  obtain ⟨k,w⟩ := e.read h v r
  have z := mt (e.fresh_iff h.small rfl).mp r
  refine ⟨g,⟨Subset.refl _,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,?_,?_,k,w,(insert_eq_of_mem k).symm⟩
  · rw [assign,ite_eq_right z,Log.push,ite_eq_right r];exact e
  rw [assign,ite_eq_right z];exact y

end Pass
end NR15.WP
