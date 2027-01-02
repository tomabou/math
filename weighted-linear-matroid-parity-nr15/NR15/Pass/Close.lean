import NR15.Pass.Emit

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

namespace Engine
variable (e : Engine J g chan box tariff feed)
include e

theorem renew (u : At J g box root (L ++ [act₀]) w₀)
    (frames : List (Back.Frame F)) (fr : Back.Frame F) (G₀ : Finset ℕ)
    (l₀ : List (Front.Job F)) (s₀ : Front.State F X) (ρ₀ : Rate (Front.State F X)) :
    ∃ r, Active J sens box ρ₀ feed w₀ (pack (fr::frames)) G₀ s₀
      (Front.post (nextCall F) :: l₀) (w₀.change r) (pack (fr::frames)) G₀ s₀ l₀ 2 ∧
      At J g box root (L ++ [fr.2]) (w₀.change r) := by
  obtain ⟨r,t,h⟩ := (e.port.passive u.ok).erase u.desk
  obtain ⟨r',m,v⟩ := e.toLab.postStep (u.output h) fr.2 (pack (fr::frames),0) []
  refine ⟨r',Gate.go (k:=1) ?_ rfl,v⟩
  apply e.pass (m₀:=nextCall F) (w₁:=w₀.change r) (show 10 ≠ 8 by decide) (show 10 ≠ 9 by decide) rfl
    _ rfl t m
  change Back.initial (w₀.state J (pack (fr::frames),0),nextCall F) = _
  let s := w₀.state J (pack (fr::frames),0)
  have g : Stack.front (Back.frame s) = fr := Stack.get_put .. 
  change Back.initial (s,_) = _
  simp only [Back.initial,show Back.depth s = 0 from rfl,ite_true,show op (nextCall F) = 10 from rfl,
    ite_eq_right (show 10 ≠ 9 by decide),g]
  rfl

theorem release (u : At J g box root (L ++ [act₀]) w₀)
    (frames : List (Back.Frame F)) (fr : Back.Frame F) (G₀ : Finset ℕ)
    (l₀ : List (Front.Job F)) (s₀ : Front.State F X) (ρ₀ : Rate (Front.State F X)) :
    ∃ r, Active J sens box ρ₀ feed w₀ (pack (fr::frames)) G₀ s₀
      (Front.post (endCall F) :: l₀) (w₀.change r) (pack frames) G₀ s₀ l₀ 1 ∧
      At J g box root L (w₀.change r) := by
  obtain ⟨r,t,h⟩ := (e.port.passive u.ok).erase u.desk
  have m : March sens J tariff chan box (pack frames,0) (w₀.change r) [] (w₀.change r) [] 0 :=
    e.port.laws.layer.nil _
  refine ⟨r,Gate.go (k:=0) ?_ rfl,u.output h⟩
  apply e.pass (m₀:=endCall F) (w₁:=w₀.change r) (show 11 ≠ 8 by decide) (show 11 ≠ 9 by decide) rfl
    _ rfl t m
  change Back.initial (w₀.state J (pack (fr::frames),0),endCall F) = _
  let s := w₀.state J (pack (fr::frames),0)
  have g : Back.resume s = w₀.state J (pack frames,0) := by
    unfold Back.resume
    rw [show Stack.pop (Back.nullFrame F) (Back.frame s) = pack frames from Stack.remove ..]
    rfl
  change Back.initial (s,_) = _
  simp only [Back.initial,show Back.depth s = 0 from rfl,ite_true,show op (endCall F) = 11 from rfl,
    ite_eq_right (show 11 ≠ 9 by decide),ite_eq_right (show 11 ≠ 10 by decide),g]
  rfl
end Engine

end Pass
end NR15.WP
