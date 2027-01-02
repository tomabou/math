import NR15.Pass.Gate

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

def pack (l : List (Back.Frame F)) := Stack.repr (Back.nullFrame F) l
def sign (J : Zone D₀ X) (s : Front.State F X) (i j : ℕ) (r : Measure.Answer F)
    (G : Finset ℕ) := Back.augment (Front.branch s i j r) (warmTable J G)

def prompt (J : Zone D₀ X) (w : Point M Y) (stack : Back.Context F) (m : Msg F) :=
  Back.branch ((w.state J (stack,0),Stack.empty (Back.endJob F)),Back.order m)

def expect (J : Zone D₀ X) (w : Point M Y) (stack : Back.Context F)
    (n : ℕ) (l : List (Back.Job F)) (k : ℕ) (m : Msg F) :=
  Back.output (w.state J (stack,n)) (Stack.repr (Back.endJob F) l) k m

def BRun (J : Zone D₀ X) (sens : Sensor F X) (tariff : Rate (Back.State F X))
    (chan : Channel F Z) (box : Station D₀ Z Y) (w : Point M Y)
    (stack : Back.Context F) (m : Msg F) (s : Back.State F X)
    (l : List (Back.Job F)) (y : Z × Hub F) (k : ℕ) :=
  Runs (Back.robot sens) tariff chan (w.state J (stack,0)) [Back.order m] (w.hub box) s l y k

theorem BRun.launch (h : prompt J w₀ stack m₀ = expect J w₁ stack₁ n b₁ k m₁)
    (v : real m₁ = true) (t : chan (w₀.hub box) [m₁] (w₁.hub box) 0) :
    BRun J sens tariff chan box w₀ stack m₀ (w₁.state J (stack₁,n)) b₁ (w₁.hub box) (k+1) :=
  Runs.emit (i:=k) (j:=0) h v t

theorem BRun.start (h : prompt J w₀ stack m₀ = expect J w₀ stack₁ n b₁ k (blank F))
    (v : chan.Laws) :
    BRun J sens tariff chan box w₀ stack m₀ (w₀.state J (stack₁,n)) b₁ (w₀.hub box) (k+1) :=
  Runs.internal h v

theorem BRun.chain
    (e : BRun J sens tariff chan box w₀ stack m₀ (w₁.state J deck) b₁ (w₁.hub box) i)
    (t : March sens J tariff chan box deck w₁ b₁ w₂ b₂ j) (h : chan.Laws) :
    BRun J sens tariff chan box w₀ stack m₀ (w₂.state J deck) b₂ (w₂.hub box) (i+j) :=
  Runs.chain e t h

theorem BRun.accept {z : Z × Hub F}
    (e : BRun J sens tariff chan box w₀ stack m₀ e₁ b₁ z i)
    (h : chan.Laws) (v : op m₀ = 9) :
    beneath sens tariff chan (panel J sens box w₀ stack 0) [m₀]
      (((Back.robot sens).loc e₁ b₁,z.1),z.2) i := by
  have a : (Back.robot sens).enter (w₀.state J (stack,0),m₀) =
      (((Back.robot sens).loc (w₀.state J (stack,0)) [Back.order m₀],0),blank F) := by
    change Back.initial (w₀.state J (stack,0),m₀) = _
    simp only [Back.initial,show Back.depth (w₀.state J (stack,0)) = 0 from rfl,v,ite_true]
    rfl
  exact zero_add i ▸ Runs.receive a e h

end Pass
end NR15.WP
