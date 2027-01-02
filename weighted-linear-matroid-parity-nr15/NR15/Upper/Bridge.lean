import NR15.Upper.First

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


abbrev TurnLoss (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (G : Finset ℕ) (s : Front.State F X) (j : ℕ)
    (t : Point M Y) (H : Finset ℕ) (v : Front.State F X)
    (root : ℕ) (L : List (Action F)) (r : Measure.Answer F) (n : ℕ) :=
  Dropped J g box w G s (row r) j t H v root (L ++ [Atlas.take F (row r)]) n

abbrev RightLoss (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (G : Finset ℕ) (s : Front.State F X) (i j : ℕ) (a : Col F)
    (t : Point M Y) (H : Finset ℕ) (v : Front.State F X)
    (root : ℕ) (L : List (Action F)) (r : Measure.Answer F) (n : ℕ) :=
  AgainLoss J g box w G s i (row r) (secondVal r a (g.val j)) (left r)
    t H v root (L ++ [Atlas.take F (row r)]) n

theorem nextTurn (u : Turn g s₀ i j a ref₀ k result)
    (v : TurnLoss J g box w₀ G₁ s₀ j w₁ G₂ s₁ root L result n) :
    w₁.map.key (row result) = w₁.map.key (g.tag j) := by
  rw [←pivotTag u.mem]; exact v.tie

namespace Begun
variable (e : Begun J g box ρ₀ feed w₀ (pack frames) G₀ G₁ s₀ i j a ref₀ k root L result f₀ l₀ k₀)
include e

theorem turnKeep (u : Turn g s₀ i j a ref₀ k result)
    (v : TurnLoss J g box (w₀.change r₀) G₁ s₀ j w₁ G₂ s₁ root L result n)
    (w : w₁.map.Next q) :
    Refers q (fed g j) (g.val j) (A (row result)) := by
  refine ⟨e.toIssued.earlier.read.read,g.live _ u.little.mem,?_,?_⟩ <;>
    change q.Agrees (key (fed g j)) _ <;> rw [Ready.key u.little.mem]
  · exact (v.sync.named _ u.little.mem).later w
  exact (q.agrees u.cut.1.transit).as (w.link (nextTurn u v))

theorem turnRestore (u : Turn g s₀ i j a ref₀ k result)
    (v : TurnLoss J g box (w₀.change r₀) G₁ s₀ j w₁ G₂ s₁ root L result n)
    (w : w₁.map.Next q)
    (t : M.Hit root (L ++ [reserve (row result) (fed g j)]) q r₁ a (A (row result))) :
    M.Hit root L q r₁ a (g.val j) :=
  Hit.swap (Hit.restore (Hit.swap t) M.dag (q.agrees u.cut.1.transit)
    (((v.sync.named _ u.little.mem).later w).as (w.link (nextTurn u v)).symm)
    (g.live _ u.little.mem) (fun _ _ => by rw [e.toIssued.earlier.read.read]))

theorem secondRight (u : Direct g s₀ i j a ref₀ k result)
    (v : RightLoss J g box (w₀.change r₀) G₁ s₀ i j a w₁ G₂ s₁ root L result n)
    (w : w₁.map.Next q)
    (t : M.Hit root (L ++ [reserve (row result) (delta J s₀ G₁ j result f₀)]) q r₁
      (g.val (row result)) (g.val j)) :
    M.Hit root L q r₁ a (g.val j) := by
  rw [pivotValue u.mem] at t
  exact e.toIssued.rightSuccess (v.shift.next.trans w)
    (Hit.swap (Hit.restore t M.dag (q.agrees u.cut.1.transit)
      (v.agree.later w) u.cut.1.live (fun _ _ => by
        rw [show readAt A (Back.address (delta J s₀ G₁ j result f₀)) = _ from
          e.toIssued.diff.read.read])))

theorem afterTurn (u : Turn g s₀ i j a ref₀ k result)
    (v : TurnLoss J g box (w₀.change r₀) G₁ s₀ j w₁ G₂ s₁ root L result n)
    (w : w₁.map.Next q) (b : M.prize T k₁ a (g.val j)) :
    M.prize T k₁ a (A (row result)) := by
  intro P
  exact Award.swap ((e.turnKeep u v w).prize (M:=M) (Award.swap b))

theorem afterRight (u : Direct g s₀ i j a ref₀ k result)
    (v : RightLoss J g box (w₀.change r₀) G₁ s₀ i j a w₁ G₂ s₁ root L result n)
    (w : w₁.map.Next q) (b : M.prize T k₁ a (g.val j)) :
    M.prize T k₁ (g.val (row result)) (g.val j) := by
  rw [pivotValue u.mem]
  intro P
  exact Award.restore (Award.swap (e.toIssued.rightPrize (v.shift.next.trans w) b)) M.dag
    u.cut.1.live ((v.agree.later w).miss (q.agrees u.cut.1.transit))
end Begun

end Pass
end NR15.WP
