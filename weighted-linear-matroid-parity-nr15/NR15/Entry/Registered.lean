import NR15.Entry.Admit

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

variable {c₀ c₁ c₂ : Cabinet M sens Y}


namespace Admitted
variable (e : Admitted J box p c₀ x₁ x₂ a b g s₀)
    (h₀ : (counter J sens box).Ok p c₀)
    (inq : Inquiry J.top p c₀.log x₁ x₂ a b)
include e
local notation "pt" => c₀.point p r₀
local notation "i₁₀" => ticket x₁
local notation "j₁₀" => ticket x₂

theorem run (v : feed.Laws) (ρ₀ : Rate (Front.State F X)) :
    Active J sens box ρ₀ feed pt (pack []) c₀.hot c₀.front
      [register x₁,register x₂,ask F i₁₀ j₁₀] pt (pack []) c₀.hot s₀
      [ask F i₁₀ j₁₀] (addTime c₀.front x₁ x₂) := by
  rw [e.front]
  exact Runs.chain (Front.register_step v) (Front.register_step v) v

include h₀ inq

theorem fixedA (v : Fresh J.top c₀.log i₁₀) : minId s₀ i₁₀ = i₁₀ :=
  e.eq.symm ▸ h₀.2.board.newFixed inq.one v
theorem fixedB (v : Fresh J.top c₀.log j₁₀) : minId s₀ j₁₀ = j₁₀ :=
  e.eq.symm ▸ h₀.2.board.newFixed inq.two v

theorem skipped (l : minId s₀ i₁₀ = minId s₀ j₁₀) :
    deposits J c₀.log c₀.row i₁₀ j₁₀ = 0 := by
  have x : ¬ Fresh J.top c₀.log i₁₀ := by
    intro t
    have y := (e.fixedA h₀ inq t).symm.trans l
    by_cases w : Fresh J.top c₀.log j₁₀
    · exact inq.distinct (y.trans (e.fixedB h₀ inq w))
    rw [e.eq] at y
    exact h₀.2.board.absent inq.one t (y.symm ▸ h₀.2.board.fit.present _
      (h₀.2.board.read inq.two inq.other w).1)
  have y : ¬ Fresh J.top c₀.log j₁₀ := by
    intro t
    have z := (e.fixedB h₀ inq t).symm.trans l.symm
    rw [e.eq] at z
    exact h₀.2.board.absent inq.two t (z.symm ▸ h₀.2.board.fit.present _
      (h₀.2.board.read inq.one inq.known x).1)
  rw [deposits,deposit,deposit,ite_eq_right x,ite_eq_right y,add_zero]

theorem fund (w : (counter J sens box).Safe o T c₀)
    (r : M.bank o T) (x : Entries J.top o T x₁ x₂) : Fund J g box pt o T :=
  ⟨r,e.board.fin (inq.covered w.1 x),w.2⟩

theorem before :
    balance J g box o T pt c₀.hot + drawer J c₀.book T c₀.front c₀.row =
      (counter J sens box).budget p o T c₀ := by
  have eq := e.board.mat.size.trans h₀.2.board.mat.size.symm
  dsimp only [counter,Cabinet.credit,balance,escrow,purse,Back.quota,Cabinet.point]
  rw [eq]

theorem opened (d : M.Desk root L p r₀) (x : minId s₀ i₁₀ ≠ minId s₀ j₁₀) :
    Opened J g box pt (pack []) c₀.hot s₀ i₁₀ j₁₀ root L :=
  ⟨⟨h₀.2.ok,e.dir,d⟩,e.sync,⟨e.board.fit,e.ia,e.ib,x⟩,
    fun y => y.1 rfl,fun i c _ => e.pool i (e.board.mat.bound c.mem) c.fixed⟩

theorem tagA : g.tag i₁₀ = name x₁ := (e.board.mat.tag _ e.ia).trans inq.one.named.symm
theorem tagB : g.tag j₁₀ = name x₂ := (e.board.mat.tag _ e.ib).trans inq.two.named.symm

end Admitted

end Pass
end NR15.WP
