import NR15.Pass.LeftTrip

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

set_option maxHeartbeats 800000 in
theorem leafLeft (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = false) (y : active w₀.row j = false)
    (l : reverse result = true) (r : Measure.split result = false) :
    Outcome J g box feed w₀ stack G₀ s₀ i j a root L result := by
  let f := J.cfg.target (fed g j)
  have u : idOf f = j := e.earlier.ticket
  have m := e.mat.target e.earlier (g.mono _ e.earlier.mem) (Back.early e.step l r)
  have s : Slot D₀ w₀.map (idOf f) := u.symm ▸ e.pool _ e.query.little e.query.lt.le y
  obtain ⟨p,v,a'⟩ := propose m s (g.live _ e.earlier.mem) e.atPoint.ok.1
  have v' : Init J w₀.map p j := u ▸ v
  have a₀ : StandingBy J g box w₀ (w₀.reset p) :=
    ⟨v'.top.next,rfl,fun _ _ => purse_init e.atPoint h.port v'⟩
  let jobs := stepJob s₀ (g.weight i) (Back.short f₀ (cut result)) f
  have start := e.leftGate x y l r (show f = _ from rfl)
  rcases lt_or_ge j g.hi with t|t
  · rw [ite_eq_left t] at start
    have base : BRun J sens tariff chan box w₀ stack (sign J s₀ i j result G₀)
        ((w₀.reset p).state J (stack,1)) [Back.bindAt (fed g j) f,jobs]
        ((w₀.reset p).hub box) 1 := BRun.start start h.port.laws
    have fy : Back.lazy f = true := by
      change Back.lazy (fed g j) = _
      rw [fed,Back.sideCol,g.code j e.earlier.mem,ite_eq_left t];rfl
    obtain ⟨w₁,step,z,c⟩ := prebind h (e.atPoint.reset h.port v') e.query.little
      (e.sync.later v'.top.next) a' u fy t y (stack,1) [jobs]
    have by₁ : StandingBy J g box w₀ w₁ :=
      ⟨v'.top.next.trans z.step,z.base,fun o T =>
        (le_trans (Nat.le_add_right _ _) (z.paid (o:=o) (T:=T))).trans (a₀.2.2 o T)⟩
    have a₁ := base.chain step h.port.laws
    rcases (e.earlyLeft l u v' z c x).loop h.toLab (stack,1) []
        with ⟨w,n,run,pay⟩|⟨q,n,run,pay⟩
    · have settle : Settle J g box w₀ w w root L i j f :=
        ⟨pay.ready,(z.high v'.go e.query.lt).chain pay.motion,.refl _,
          (pay.motion.retain _ z.activated.1).1,pay.motion.next.link z.link,
          rfl,fun _ _ => le_rfl⟩
      exact .inl ⟨w,_,h.emit (a₁.chain run h.port.laws),e.foldLost x y by₁ u pay settle (by omega)⟩
    obtain ⟨P,w⟩ := run.hit
    have win := (h.early a₁ run).lift (fun _ t => e.success (by₁.1.trans pay.next) t)
    exact .inr ⟨q,_,win,e.foldWon x y by₁ u c.pending pay w (by omega)⟩
  rw [ite_eq_right (not_lt.mpr t)] at start
  have base : BRun J sens tariff chan box w₀ stack (sign J s₀ i j result G₀)
      ((w₀.reset p).state J (stack,1)) [jobs,Back.bindAt (fed g j) f]
      ((w₀.reset p).hub box) 1 := BRun.start start h.port.laws
  rcases (e.lateTrip l a' u v' h x t).loop h.toLab (stack,1) [Back.bindAt (fed g j) f]
      with ⟨w,n,run,pay⟩|⟨q,n,run,pay⟩
  · have ag := (e.sync.named _ e.earlier.mem).later (v'.top.next.trans pay.motion.next)
    obtain ⟨z,link,b⟩ := h.toLab.bind pay.ready e.earlier.ticket (Ready.key e.earlier.mem)
      pay.saved e.earlier.mem (u.symm ▸ e.earlier.mem) ((pay.upper j t).trans y)
      ag pay.saved.agree (g.live _ e.earlier.mem) (stack,1) []
    have settle : Settle J g box w₀ w z root L i j f :=
      ⟨b.ready,vacant_through v' pay.motion b e.query.lt,b.step,b.activated.1,b.link,b.base,
        fun o T => le_trans (Nat.le_add_right _ _) (b.paid (o:=o) (T:=T))⟩
    exact .inl ⟨z,_,h.emit ((base.chain run h.port.laws).chain link h.port.laws),
      e.foldLost x y a₀ u pay settle (by omega)⟩
  obtain ⟨P,w⟩ := run.hit
  have win := (h.early base run).lift (fun _ t => e.success (a₀.1.trans pay.next) t)
  exact .inr ⟨q,_,win,e.foldWon x y a₀ u a' pay w (by omega)⟩

end Issued
end Pass
end NR15.WP
