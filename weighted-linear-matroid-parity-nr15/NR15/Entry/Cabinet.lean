import NR15.Entry.Prune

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


abbrev UnitA (F X : Type) := Session (Front.State F X) (Front.Job F)
abbrev StageA (F X Z : Type) := UnitA F X × Finset ℕ × StageB F X Z

def above (sens : Sensor F X) (ρ : Rate (Front.State F X)) (feed : Feed F X Z) :
    Channel F (StageA F X Z) := Stage (Front.robot sens) ρ feed

structure Lift (J : Zone D₀ X) (sens : Sensor F X) (chan : Channel F Z)
    (box : Station D₀ Z Y) (tariff : Rate (Back.State F X)) (feed : Feed F X Z) : Prop where
  port : Handling J chan box
  cache : Cache J (beneath sens tariff chan) feed
  rows : Seen R M.hue J.cfg.total

theorem Lift.engine (v : Lift J sens chan box tariff feed) (m : Match J g) :
    Engine J g chan box tariff feed := ⟨⟨m,v.port⟩,v.cache,v.rows⟩

structure Cabinet (M : Model R V A) (sens : Sensor F X) (Y : Type) where
  book : Book R V A sens
  front : Front.State F X
  log : Log F
  row : Index F
  hot : Finset ℕ
  base : Y

def Cabinet.point (t : Cabinet M sens Y) (p : Atlas R V A) (r : Reply F) : Point M Y :=
  ⟨p,t.row,t.base,r⟩

def Cabinet.see (J : Zone D₀ X) (box : Station D₀ Z Y)
    (c : Cabinet M sens Y) : StageA F X Z :=
  ((Front.robot sens).loc c.front [],c.hot,
    (Back.robot sens).loc (J.cfg,c.row,pack [],0) [],box.see c.base)

def Cabinet.credit (J : Zone D₀ X) (box : Station D₀ Z Y)
    (p o : Atlas R V A) (T : Caps) (c : Cabinet M sens Y) :=
  balance J c.book box o T (c.point p (emptyReply F)) c.hot + drawer J c.book T c.front c.row

def Reserved (_J : Zone D₀ X) (p : Atlas R V A) (s : Front.State F X)
    (idx : Index F) : Prop :=
  ∀ i, i < M.tickets → minId s i = i → active idx i = false → Slot D₀ p i

structure SoundAt (J : Zone D₀ X) (box : Station D₀ Z Y)
    (p : Atlas R V A) (c : Cabinet M sens Y) : Prop where
  board : Board J c.book c.front c.log
  sync : Sync c.book c.front p
  dir : Directory J c.book (box.log c.base) p c.row
  ok : box.Ok p c.base
  pool : Reserved J p c.front c.row

def counter (J : Zone D₀ X) (sens : Sensor F X) (box : Station D₀ Z Y) :
    Station J.top (StageA F X Z) (Cabinet M sens Y) where
  see := Cabinet.see J box
  log := Cabinet.log
  sound := SoundAt J box
  cover := fun o T c => box.Safe o T c.base
  budget := Cabinet.credit J box

theorem Board.fin (e : Board J g s₀ a₀) (v : Log.Covered J.top o T a₀) :
    Finance J g o T := by
  intro i h l
  rw [e.mat.hi] at l
  have t := v i ((e.log _).mpr ⟨l,h⟩)
  rw [e.mat.tag _ h]
  exact ⟨t.paid l,t.rich l⟩

end Pass
end NR15.WP
