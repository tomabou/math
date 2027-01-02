import NR15.Entry.Registered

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


def parked (g : Book R V A sens) (s : Front.State F X) (l : Log F) (w : Point M Y)
    (G : Finset ℕ) : Cabinet M sens Y := ⟨g,s,l,w.row,G,w.base⟩

theorem spent (J : Zone D₀ X) (box : Station D₀ Z Y) (o : Atlas R V A)
    (T : Caps) (g : Book R V A sens) (s : Front.State F X) (l : Log F)
    (w : Point M Y) (G : Finset ℕ) :
    (counter J sens box).budget w.map o T (parked g s l w G) =
      purseAt J g box o T w G s M.tickets + unused J g T + vault J g s w.row := by
  dsimp only [counter,Cabinet.credit,parked,drawer,purseAt,balance,escrow,purse,Cabinet.point]
  omega

namespace Admitted
variable (e : Admitted J box p c₀ x₁ x₂ a b g s₀)
    (h₀ : (counter J sens box).Ok p c₀)
    (inq : Inquiry J.top p c₀.log x₁ x₂ a b)
include e
local notation "pt" => c₀.point p r₀
local notation "i₁₀" => ticket x₁
local notation "j₁₀" => ticket x₂

include h₀ inq

local notation "log₁" => c₀.log.send J.top x₁ x₂
local notation "port₀" => counter J sens box
local notation "elapsed" => addTime c₀.front x₁ x₂

theorem ok (nxt : p.Next w₁.map) (v : At J g box root L w₁)
    (y : Sync g s₁ w₁.map) (l : Reserved J w₁.map s₁ w₁.row) (U : Finset ℕ) :
    (port₀).Ok w₁.map (parked g s₁ log₁ w₁ U) :=
  ⟨(inq.valid h₀.1).later nxt,⟨{e.board with fit := y.fit},y,v.dir,v.ok,l⟩⟩

theorem skipFail (l : minId s₀ i₁₀ = minId s₀ j₁₀) :
    (port₀).Fail p p c₀ (parked g s₀ log₁ pt c₀.hot) x₁ x₂ (elapsed+1) := by
  intro o T _ _ z f
  refine ⟨⟨inq.covered z.1 f.1,z.2⟩,?_⟩
  have q := e.bound o T f.1
  rw [e.skipped h₀ inq l] at q
  rw [← e.before (r₀:=r₀) h₀ inq,Nat.succ_mul]
  change _ + (balance J g box o T pt c₀.hot + drawer J g T s₀ c₀.row) ≤ _
  dsimp only [Station.cost]
  omega

theorem fail (r : Front.Returned g s₀ s₁ i₁₀ j₁₀)
    (v : Dropped J g box pt c₀.hot s₀ i₁₀ j₁₀ w₁ G₁ s₁ root L n) :
    (port₀).Fail p w₁.map c₀ (parked g s₁ log₁ w₁ G₁) x₁ x₂ (elapsed+n) := by
  intro o T d z y f
  have allow : M.allow o T (g.tag j₁₀) :=
    White.alias f.2 (d.link ((e.tagA h₀ inq) ▸ v.tie))
  have sz := e.board.mat.bound r.order.top.mem
  obtain ⟨safe,price⟩ := v.paid o T M.tickets d (e.fund h₀ inq y z f.1) allow sz
  refine ⟨⟨inq.covered y.1 f.1,safe⟩,?_⟩
  have w := e.bound o T f.1
  have a₁ := paid_stakes (idx:=c₀.row) r.order (e.fixedA h₀ inq) (e.fixedB h₀ inq)
  have a₂ := reserve_lost (J:=J) r v.shift.retain v.left
  rw [spent,← e.before (r₀:=r₀) h₀ inq,add_mul]
  change _ ≤ _ + (Line.fare J.top c₀.log i₁₀ j₁₀ + 32*M.scale)
  dsimp only [purseAt,drawer,Cabinet.point] at w price a₂ ⊢
  omega

end Admitted

end Pass
end NR15.WP
