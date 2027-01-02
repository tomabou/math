import NR15.Pass.Close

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

variable {act₁ : Action F}
namespace Engine
variable (e : Engine J g chan box tariff feed)
include e

theorem insert (u : At J g box root L w₀)
    (a : Action F) (stack : Back.Context F) (G₀ : Finset ℕ)
    (l₀ : List (Front.Job F)) (s₀ : Front.State F X) (ρ₀ : Rate (Front.State F X)) :
    ∃ r, Active J sens box ρ₀ feed w₀ stack G₀ s₀
      (Front.post (WP.push a) :: l₀) (w₀.change r) stack G₀ s₀ l₀ 1 ∧
      At J g box root (L ++ [a]) (w₀.change r) := by
  obtain ⟨r,t,h⟩ := (e.under (stack:=stack) (G₀:=G₀) u).insert u.desk a
  exact ⟨r,Front.post_send (j:=0) rfl t,u.output h⟩

theorem repeatStep (u : At J g box root L w₀) (i j : ℕ) (f : Ref F) (k : ℕ)
    (stack : Back.Context F) (G₀ : Finset ℕ)
    (l₀ : List (Front.Job F)) (s₀ : Front.State F X) (ρ₀ : Rate (Front.State F X)) :
    ∃ r, Active J sens box ρ₀ feed w₀ stack G₀ s₀
      (repeatJob i j f k :: l₀) (w₀.change r) stack G₀ s₀
        (proc i (minId s₀ j) f k :: refund F :: l₀) 1 ∧
      At J g box root (L ++ [Front.remember s₀ j]) (w₀.change r) := by
  obtain ⟨r,t,h⟩ := (e.under (stack:=stack) (G₀:=G₀) u).insert u.desk (Front.remember s₀ j)
  exact ⟨r,Front.pivot_step (k:=0) t,u.output h⟩

theorem delete (u : At J g box root (L ++ [act₀]) w₀)
    (stack : Back.Context F) (G₀ : Finset ℕ)
    (l₀ : List (Front.Job F)) (s₀ : Front.State F X) (ρ₀ : Rate (Front.State F X)) :
    ∃ r, Active J sens box ρ₀ feed w₀ stack G₀ s₀
      (refund F :: l₀) (w₀.change r) stack G₀ s₀ l₀ 1 ∧
      At J g box root L (w₀.change r) := by
  obtain ⟨r,t,h⟩ := (e.under (stack:=stack) (G₀:=G₀) u).erase u.desk
  exact ⟨r,Front.post_send (j:=0) rfl t,u.output h⟩

theorem removeBoth (u : At J g box root (L ++ [act₀] ++ [act₁]) w₀)
    (stack : Back.Context F) (G₀ : Finset ℕ)
    (l₀ : List (Front.Job F)) (s₀ : Front.State F X) (ρ₀ : Rate (Front.State F X)) :
    ∃ r, Active J sens box ρ₀ feed w₀ stack G₀ s₀
      (refund F :: refund F :: l₀) (w₀.change r) stack G₀ s₀ l₀ 2 ∧
      At J g box root L (w₀.change r) := by
  obtain ⟨_,t,h⟩ := e.delete u stack G₀ (refund F :: l₀) s₀ ρ₀
  obtain ⟨r,t',h'⟩ := e.delete h stack G₀ l₀ s₀ ρ₀
  exact ⟨r,t.chain t' e.cache.laws,h'⟩
end Engine

end Pass
end NR15.WP
