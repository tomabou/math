import NR15.Entry.Finish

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


namespace Admitted
variable (e : Admitted J box p c₀ x₁ x₂ a b g s₀)
    (h₀ : (counter J sens box).Ok p c₀)
    (inq : Inquiry J.top p c₀.log x₁ x₂ a b)
include e
local notation "pt" => c₀.point p r₀
local notation "i₁₀" => ticket x₁
local notation "j₁₀" => ticket x₂

include h₀ inq

theorem won (r : Order g s₀ i₁₀ j₁₀)
    (v : FoundAt J g box pt c₀.hot s₀ i₁₀ j₁₀ q n) :
    (counter J sens box).Won p q c₀ x₁ x₂ a b (addTime c₀.front x₁ x₂+n) := by
  intro o T d z y f h
  have m := e.board.mat
  have top : ∀ k ∈ g.domain, Short R (g.val k) J.top.cut :=
    fun k l => (show Short R (g.val k) g.hi from g.below k l).up m.hi.le
  have price := v.paid o T M.tickets J.top.cut d (e.fund h₀ inq y z f) (m.bound r.top.mem)
    J.ordered (top _ r.top.mem) (top _ r.bot.mem) (by rwa [e.va,e.vb])
  have w := e.bound o T f
  have a₁ := paid_stakes (idx:=c₀.row) r (e.fixedA h₀ inq) (e.fixedB h₀ inq)
  have a₂ := reserve_pay (J:=J) (idx:=c₀.row) r
  rw [← e.before (r₀:=r₀) h₀ inq,add_mul]
  change _ ≤ _ + (Line.fare J.top c₀.log i₁₀ j₁₀ + 32*M.scale)
  dsimp only [purseAt,drawer,Cabinet.point] at w price ⊢
  omega

theorem ignored (l : minId s₀ i₁₀ = minId s₀ j₁₀) :
    p.key (name x₁) = p.key (name x₂) := by
  rw [← e.tagA h₀ inq,← e.tagB h₀ inq,← e.sync.equal _ e.ia,← e.sync.equal _ e.ib,l]

omit h₀ inq in
theorem failure (w : Active J sens box ρ₀ feed pt (pack []) c₀.hot s₀
    [ask F i₁₀ j₁₀] w₁ (pack []) G₁ s₁ [] n) (v : feed.Laws) :
    above sens ρ₀ feed (Cabinet.see J box c₀,false,r₀) [probe (x₁,x₂)]
      (Cabinet.see J box (parked g s₁ (c₀.log.send J.top x₁ x₂) w₁ G₁),false,w₁.out)
      (addTime c₀.front x₁ x₂+n) :=
  Front.received v ((e.run v ρ₀).chain w v)

omit h₀ inq in
theorem success (w : WinAt J sens box ρ₀ feed pt (pack []) c₀.hot s₀
    [ask F i₁₀ j₁₀] q root L (g.val i₁₀) (g.val j₁₀) n) (v : feed.Laws) :
    ∃ z t, above sens ρ₀ feed (Cabinet.see J box c₀,false,r₀) [probe (x₁,x₂)]
      (z,true,t) (addTime c₀.front x₁ x₂+n) ∧ M.Hit root L q t a b := by
  obtain ⟨r,d,z,t,l,h⟩ := w.extend (e.run v ρ₀) v
  rw [e.va,e.vb] at h
  exact ⟨((Front.robot sens).loc r d,z),t,Front.received v l,h⟩
end Admitted

end Pass
end NR15.WP
