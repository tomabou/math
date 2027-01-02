import NR15.Pass.Pulse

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
theorem emit (v : BRun J sens tariff chan box w₀ stack (sign J s₀ i j result G₀)
    (w₁.state J (stack₁,n)) [] (w₁.hub box) k) :
    Gate J sens box feed w₀ stack G₀ (Front.branch s₀ i j result) w₁ stack₁ n k :=
  e.cache.move (z:=panel J sens box w₀ stack 0) (t:=panel J sens box w₁ stack₁ n)
    (m:=Front.branch s₀ i j result) (show 9 ≠ 8 by decide) rfl (v.accept e.port.laws rfl)

theorem early (v : BRun J sens tariff chan box w₀ stack (sign J s₀ i j result G₀)
    (w₁.state J deck) b₁ (w₁.hub box) k)
    (u : Strike sens J tariff chan box deck w₁ b₁ q root L a b m) :
    Early J sens box feed w₀ stack G₀ (Front.branch s₀ i j result) q root L a b (k+m) := by
  obtain ⟨s,t,z,r,h,r'⟩ := u
  have f : BRun J sens tariff chan box w₀ stack (sign J s₀ i j result G₀)
      s t (z,true,r) (k+m) := Runs.chain v h e.port.laws
  exact ⟨_,r,e.cache.move (z:=panel J sens box w₀ stack 0)
    (t:=(((Back.robot sens).loc s t,z),true,r)) (m:=Front.branch s₀ i j result)
    (show 9 ≠ 8 by decide) rfl (f.accept e.port.laws rfl),r'⟩

theorem pass (h : op m₀ ≠ 8) (r : op m₀ ≠ 9) (u : real m₀ = true)
    (v : (Back.robot sens).enter (w₀.state J (stack,0),m₀) =
      (((Back.robot sens).loc (w₁.state J (stack₁,0)) b₁,0),m₁))
    (x : real m₁ = true) (a : chan (w₀.hub box) [m₁] (w₁.hub box) 0)
    (d : March sens J tariff chan box (stack₁,0) w₁ b₁ w₂ [] k) :
    Gate J sens box feed w₀ stack G₀ m₀ w₂ stack₁ 0 k := by
  apply e.cache.move (z:=panel J sens box w₀ stack 0) (t:=panel J sens box w₂ stack₁ 0) h u
  rw [storeAt,ite_eq_right r]
  exact zero_add k ▸ e.port.laws.layer.right (Port.pass (Robot.take v) x a) d

end Engine

theorem Gate.go (v : Gate J sens box feed w₀ stack G₀ m₀ w₁ stack₁ 0 k)
    (h : real m₀ = true) :
    Active J sens box ρ₀ feed w₀ stack G₀ s₀ (Front.post m₀ :: l₀)
      w₁ stack₁ G₀ s₀ l₀ (1+k) := Front.post_send h v

theorem Early.go (v : Early J sens box feed w₀ stack G₀ m₀ q root L a b k)
    (h : real m₀ = true) :
    WinAt J sens box ρ₀ feed w₀ stack G₀ s₀ (Front.post m₀ :: l₀)
      q root L a b (1+k) := by
  obtain ⟨_,_,y,f⟩ := v
  exact ⟨_,_,_,_,Front.post_send h y,f⟩

end Pass
end NR15.WP
