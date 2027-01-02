import NR15.Pass.Issued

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

namespace Issued
variable (e : Issued J g box w₀ stack G₀ s₀ i j a ref₀ k root L result f₀)
include e

theorem current :
    Back.current (w₀.state J (stack,0)) (sign J s₀ i j result G₀) = f₀ := by
  rw [Back.current,e.literal]
  simp only [e.front.1]
  rfl

theorem second :
    Back.second (w₀.state J (stack,0)) (sign J s₀ i j result G₀) = fed g j := by
  change Back.sideCol J.cfg.high (Front.atId s₀ j) = _
  rw [e.mat.shape.hi,Front.atId,e.sync.fit.table];rfl

theorem borrow :
    Back.borrow (w₀.state J (stack,0)) (sign J s₀ i j result G₀) = Back.short f₀ (cut result) := by
  rw [Back.borrow,e.current];rfl

theorem later (x : Carries g f₁ i b) (f : Film F) :
    Back.later (w₀.state J (stack,0)) (sign J s₀ i j result G₀) f₁ f =
      stepJob s₀ (g.weight i) f₁ f := by
  have z : J.cfg.width f₁ = g.weight i := congrArg Prod.fst (e.mat.shape.panel x)
  change stepJob s₀ (J.cfg.width f₁) _ _ = _
  rw [z]

theorem shortcut :
    Back.shortcut (w₀.state J (stack,0)) (sign J s₀ i j result G₀) =
      (active w₀.row i || active w₀.row j) := by
  rw [Back.shortcut,e.front.1,e.front.2];rfl

theorem leftAt (x : active w₀.row i = false) (y : active w₀.row j = false)
    (v : reverse result = true) :
    prompt J w₀ stack (sign J s₀ i j result G₀) =
      Back.cutLeft (w₀.state J (stack,0)) (sign J s₀ i j result G₀) (Stack.empty (Back.endJob F)) := by
  rw [prompt,Back.branch]
  have hh : Back.shortcut (w₀.state J (stack,0)) (sign J s₀ i j result G₀) ≠ true := by
    rw [e.shortcut,x,y];decide
  erw [ite_eq_right hh]
  exact ite_eq_left v

theorem rightAt (x : active w₀.row i = false) (y : active w₀.row j = false)
    (v : reverse result = false) :
    prompt J w₀ stack (sign J s₀ i j result G₀) =
      Back.cutRight (w₀.state J (stack,0)) (sign J s₀ i j result G₀)
        (Stack.empty (Back.endJob F)) (Back.delta (diffOf J s₀ G₀ j result f₀)) (delay J i result) := by
  rw [prompt,Back.branch]
  have hh : Back.shortcut (w₀.state J (stack,0)) (sign J s₀ i j result G₀) ≠ true := by
    rw [e.shortcut,x,y];decide
  have hu : Back.rev (sign J s₀ i j result G₀) ≠ true := Bool.eq_false_iff.mp v
  erw [ite_eq_right hh,ite_eq_right hu]
  rw [Back.right]
  simp only [Back.st,Back.item,Back.order,Back.rest,Back.exactInput,e.borrow]
  rw [←e.cost];rfl

theorem fast (x : active w₀.row i = true ∨ active w₀.row j = true) :
    prompt J w₀ stack (sign J s₀ i j result G₀) =
      Back.replace (w₀.state J (stack,0)) (sign J s₀ i j result G₀) (Stack.empty (Back.endJob F)) := by
  rw [prompt,Back.branch]
  exact ite_eq_left (e.shortcut.trans (Bool.or_eq_true_iff.mpr x))
end Issued

end Pass
end NR15.WP
