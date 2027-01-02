import NR15.Pass.Silent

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


abbrev UnitB (F X : Type) := Session (Back.State F X) (Back.Job F)
abbrev StageB (F X Z : Type) := UnitB F X × Z
abbrev Feed (F X Z : Type) := CacheChan F (StageB F X Z)

def beneath (sens : Sensor F X) (tariff : Rate (Back.State F X)) (chan : Channel F Z) :
    Channel F (StageB F X Z) := Stage (Back.robot sens) tariff chan

def panel (J : Zone D₀ X) (sens : Sensor F X) (box : Station D₀ Z Y)
    (w : Point M Y) (u : Back.Context F) (n : ℕ) : StageB F X Z × Hub F :=
  (((Back.robot sens).loc (w.state J (u,n)) [],box.see w.base),false,w.out)

def baseState (J : Zone D₀ X) (sens : Sensor F X) (box : Station D₀ Z Y)
    (w : Point M Y) (u : Back.Context F) (G : Finset ℕ) (n : ℕ) :=
  pairAt G (panel J sens box w u n)

def inlet (J : Zone D₀ X) (sens : Sensor F X) (box : Station D₀ Z Y)
    (w : Point M Y) (u : Back.Context F) (G : Finset ℕ) :=
  baseState J sens box w u G 0

variable {feed : Feed F X Z}

structure Engine (J : Zone D₀ X) (g : Book R V A sens) (chan : Channel F Z)
    (box : Station D₀ Z Y) (tariff : Rate (Back.State F X)) (feed : Feed F X Z) : Prop
    extends Lab J g chan box tariff where
  cache : Cache J (beneath sens tariff chan) feed
  rows : Seen R M.hue J.cfg.total

theorem screen (c : chan.Laws) (w : Point M Y) (u : Back.Context F) (sens : Sensor F X)
    (J : Zone D₀ X) (box : Station D₀ Z Y) :
    Front.Mask (beneath sens tariff chan) (panel J sens box w u) := by
  refine ⟨stage_laws c,?_⟩
  intro d m _
  let a := w.state J (u,d+1)
  let b := w.state J (u,advanceSkip (d+1) m)
  have h : (Back.robot sens).enter (a,m) = (((Back.robot sens).loc b [],0),blank F) := rfl
  exact c.head (Robot.take h) rfl

theorem transparent (c : Relay chan M.conf (box.see w₀.base)) :
    Relay (beneath sens tariff chan) M.conf
      ((Back.robot sens).loc (w₀.state J (stack,0)) [],box.see w₀.base) := by
  apply idle_relay c
  intro m r
  have h : op m < 7 := of_decide_eq_true (Bool.and_eq_true_iff.mp r).2
  change Back.initial (w₀.state J (stack,0),m) = _
  simp only [Back.initial,show Back.depth (w₀.state J (stack,0)) = 0 from rfl,
    ite_eq_right (show op m ≠ 9 by omega),ite_eq_right (show op m ≠ 10 by omega),
    ite_eq_right (show op m ≠ 11 by omega),ite_true]
  rfl

theorem Engine.under (e : Engine J g chan box tariff feed)
    (v : At J g box root L w₀) :
    Relay feed M.conf (inlet J sens box w₀ stack G₀).1 :=
  e.cache.relay (transparent (sens:=sens) (tariff:=tariff) (stack:=stack) (J:=J)
    (w₀:=w₀) (box:=box) (e.port.passive v.ok)) G₀

theorem Engine.curtain (e : Engine J g chan box tariff feed)
    (w : Point M Y) (u : Back.Context F) :
    Curtain J g (beneath sens tariff chan) feed (panel J sens box w u) :=
  ⟨e.mat,e.cache,screen e.port.laws w u sens J box⟩

end Pass
end NR15.WP
