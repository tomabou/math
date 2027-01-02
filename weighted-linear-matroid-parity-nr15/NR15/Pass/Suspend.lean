import NR15.Pass.Decode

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

theorem move (h : Engine J g chan box tariff feed)
    (v : prompt J w₀ stack (sign J s₀ i j result G₀) =
      expect J w₀ (Stack.put fr stack) 0 [] m (WP.push (Atlas.take F (row result))))
    (l₀ : List (Front.Job F)) (ρ₀ : Rate (Front.State F X)) :
    ∃ r, Active J sens box ρ₀ feed w₀ stack G₀ s₀
      (Front.post (Front.branch s₀ i j result) :: l₀)
      (w₀.change r) (Stack.put fr stack) G₀ s₀ l₀ (1+(m+1)) ∧
      At J g box root (L ++ [Atlas.take F (row result)]) (w₀.change r) := by
  obtain ⟨r,t,y⟩ := (h.port.passive e.atPoint.ok).insert e.atPoint.desk (Atlas.take F (row result))
  refine ⟨r,Gate.go (h.emit ?_) rfl,e.atPoint.output y⟩
  exact BRun.launch (w₁:=w₀.change r) v rfl t

def turned (g : Book R V A sens) (f : Film F) (j : ℕ) (r : Measure.Answer F) :
    Back.Frame F := (f,reserve (row r) (fed g j))

def forward (d : Film F) (r : Measure.Answer F) : Back.Frame F := (d,reserve (row r) d)

theorem turn (x : active w₀.row i = false) (y : active w₀.row j = false)
    (v : reverse result = true) (u : Measure.split result = true) :
    prompt J w₀ stack (sign J s₀ i j result G₀) =
      expect J w₀ (Stack.put (turned g f₀ j result) stack)
        0 [] 0 (WP.push (Atlas.take F (row result))) := by
  have z : Back.openNode (sign J s₀ i j result G₀) = true := u
  rw [e.leftAt x y v,Back.cutLeft]
  simp only [ite_eq_left z,e.second,e.current]
  rfl

theorem right (x : active w₀.row i = false) (y : active w₀.row j = false)
    (v : reverse result = false) (u : Measure.split result = true) :
    prompt J w₀ stack (sign J s₀ i j result G₀) =
      expect J w₀ (Stack.put (forward (Back.delta (diffOf J s₀ G₀ j result f₀)) result) stack)
        0 [] (delay J i result) (WP.push (Atlas.take F (row result))) := by
  have z : Back.openNode (sign J s₀ i j result G₀) = true := u
  rw [e.rightAt x y v,Back.cutRight]
  simp only [ite_eq_left z];rfl
end Issued

end Pass
end NR15.WP
