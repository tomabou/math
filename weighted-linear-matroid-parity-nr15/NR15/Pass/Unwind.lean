import NR15.Pass.FastLast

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

theorem untrim (v : w₀.map.Next q) (h : q.Agrees (g.tag j) (trim result a)) :
    q.Agrees (g.tag j) a :=
  Cut.Tag.change h fun _ l n => (e.step.agree ((e.sync.later v).includes e.query.little.mem) _ l n).symm

theorem unwind (v : w₀.map.Next q) (h : q.Agrees (g.tag j) (secondVal result a (g.val j))) :
    q.Agrees (g.tag j) a :=
  e.untrim v (Cut.Tag.unsub h ((e.sync.later v).named _ e.query.little.mem))

theorem success (v : w₀.map.Next q) (h : M.Hit root L q r₀ (trim result a) (g.val j)) :
    M.Hit root L q r₀ a (g.val j) :=
  Hit.swap (Hit.alter (Hit.swap h) M.dag ((e.sync.later v).named _ e.query.little.mem)
    fun _ l n => (e.step.agree ((e.sync.later v).includes e.query.little.mem) _ l n).symm)

theorem rightSuccess (v : w₀.map.Next q)
    (h : M.Hit root L q r₀ (g.val j) (secondVal result a (g.val j))) :
    M.Hit root L q r₀ a (g.val j) :=
  e.success v (Hit.swap (Hit.back h))

theorem trimPrize (v : w₀.map.Next q) (h : M.prize T u a (g.val j)) :
    M.prize T u (trim result a) (g.val j) := by
  have w := e.sync.later v
  have y := w.named _ e.query.little.mem
  intro P
  exact Award.swap (Award.relate (Award.swap h) M.dag y y (g.live _ e.query.little.mem)
    fun _ l n => (e.step.agree (w.includes e.query.little.mem) _ l n).symm)

theorem rightPrize (v : w₀.map.Next q) (h : M.prize T u a (g.val j)) :
    M.prize T u (g.val j) (secondVal result a (g.val j)) :=
  Award.sub (Award.swap (e.trimPrize v h)) (coeff result)

theorem visible :
    Back.visible (Back.delta (diffOf J s₀ G₀ j result f₀)) = true ↔
      Present R (secondVal result a (g.val j)) :=
  e.diff.now.test e.step.pure.1

theorem empty (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = false) (y : active w₀.row j = false)
    (l : reverse result = false) (r : Measure.split result = false)
    (z : ¬Present R (secondVal result a (g.val j))) :
    Outcome J g box feed w₀ stack G₀ s₀ i j a root L result := by
  have w : prompt J w₀ stack (sign J s₀ i j result G₀) =
      expect J w₀ stack 1 [] (delay J i result) (blank F) := by
    have o : Back.openNode (sign J s₀ i j result G₀) ≠ true := Bool.eq_false_iff.mp r
    rw [e.rightAt x y l,Back.cutRight,ite_eq_right o,ite_eq_right (mt e.visible.mp z)]
    rfl
  have d : w₀.map.Agrees (g.tag j) a :=
    e.unwind (.refl _) (Cut.Tag.vanish fun k t _ => by_contra fun b => z ⟨k,t,b⟩)
  refine .inl ⟨w₀,_,h.emit (BRun.start w h.port.laws),e.atPoint,.refl _,d,?_⟩
  intro o T _ p _ _
  refine ⟨p.safe,?_⟩
  have x₀ := empty_charge e.mat x y e.step z
  have x₁ := scale_fee J i
  rw [Nat.succ_mul,dispatchCost];omega
end Issued

end Pass
end NR15.WP
