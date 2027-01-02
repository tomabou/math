import NR15.Pass.ShortRight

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

theorem noReverse (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = false) (y : active w₀.row j = false)
    (l : reverse result = false) (r : Measure.split result = false) :
    Outcome J g box feed w₀ stack G₀ s₀ i j a root L result := by
  by_cases z : Present R (secondVal result a (g.val j))
  · let f := J.cfg.target (Back.delta (diffOf J s₀ G₀ j result f₀))
    have u : idOf f = i := e.diff.ticket
    have m := e.mat.target e.diff.toCarries e.step.pure (Back.late e.step l r)
    have s : Slot D₀ w₀.map (idOf f) := u.symm ▸ e.pool _ e.query.big le_rfl x
    obtain ⟨p,v,a'⟩ := propose m s z e.atPoint.ok.1
    have v' : Init J w₀.map p i := u ▸ v
    have t := e.earlyTrip (e.atPoint.reset h.port v') y a' (u.symm ▸ e.query.big.mem)
      v'.top.next rfl (fun _ y h => v'.free _ y (h.trans_lt e.query.lt).ne)
    have base : BRun J sens tariff chan box w₀ stack (sign J s₀ i j result G₀)
        ((w₀.reset p).state J (stack,1))
        [stepJob s₀ (opening g j) (fed g j) f,Back.bindAt (fed g j) f]
        ((w₀.reset p).hub box) (delay J i result+1) :=
      BRun.start (e.rightGate x y l r z rfl) h.port.laws
    rcases t.loop h.toLab (stack,1) [Back.bindAt (fed g j) f]
        with ⟨w,n,run,pay⟩|⟨q,n,run,pay⟩
    · obtain ⟨a,b,c⟩ := e.bind h pay y t.member v'.top.next []
      exact .inl ⟨a,_,h.emit ((base.chain run h.port.laws).chain b h.port.laws),
        e.leafLost h x y v' u pay c⟩
    obtain ⟨P,w⟩ := run.hit
    have win := (h.early base run).lift
      (fun _ t => e.rightSuccess (v'.top.next.trans pay.next) t)
    exact .inr ⟨q,_,win,e.leafWon h x y v' u a' pay w⟩
  exact e.empty h x y l r z

end Issued
end Pass
end NR15.WP
