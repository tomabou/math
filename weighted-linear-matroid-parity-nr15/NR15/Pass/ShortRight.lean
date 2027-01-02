import NR15.Pass.Leaf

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

theorem leafLost (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = false) (y : active w₀.row j = false)
    (v : Init J w₀.map p i) (t : idOf f₁ = i)
    (r : Line.Returned J g box f₁ (g.val j) (secondVal result a (g.val j)) j
      (opening g j) (w₀.reset p) w₁ root L n)
    (b : Bound J g box root L j f₁ w₁ w₂) :
    Lost J g box w₀ w₂ i j a root L (delay J i result+1+n+1) := by
  have m := v.go.chain (b.high r.motion e.query.lt)
  have a' := (r.saved.agree.later b.step).as b.link.symm
  refine ⟨b.ready,m,e.unwind m.next a',?_⟩
  intro o T f d c u
  have y' := b.step.trans f
  have l := f.link b.link
  have t' := u.alias l
  have z : Deferred J o T f₁ := by
    apply Permit.defer _ r.saved.toExport
    rw [t]
    exact .inl fun _ => ⟨c,t'.2⟩
  have touch : ∀ l ∈ g.zone, g.val j l ≠ 0 → o.key l = o.key (g.tag j) :=
    fun k m e => (y'.link (r.touched k m e)).trans l.symm
  obtain ⟨s',a₁⟩ := r.paid o T y' d.bank d.safe t'.1
    (benefit e.mat e.query.little e.sync.fit d.cash l) z
  refine ⟨b.base.symm ▸ s',?_⟩
  have a₂ := b.paid (o:=o) (T:=T)
  have a₃ := purse_init (o:=o) (T:=T) e.atPoint h.port v
  have a₄ := opening_spot e.mat e.sync.fit e.query.little d.bank d.cash touch
  have a₅ := e.possible x y (box.log w₀.base)
  have a₆ := e.release m.retain y b.activated.1 d.bank d.cash touch
  rw [reserveFee] at a₂
  rw [reportAt,t,show (w₀.reset p).base = w₀.base from rfl] at a₁
  rw [no_payback (Or.inr b.activated.1)]
  simp only [escrow,dispatchCost,add_mul,one_mul];omega

theorem leafWon (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = false) (y : active w₀.row j = false)
    (v : Init J w₀.map p i) (t : idOf f₁ = i)
    (m : Pending J p (box.log w₀.base) f₁ (secondVal result a (g.val j)))
    (r : Rewarded J g box f₁ (g.val j) (secondVal result a (g.val j)) j
      (opening g j) (w₀.reset p) q n)
    (z : Best R (Pair V A (g.val j) (secondVal result a (g.val j))) P) :
    Won J g box w₀ q i j a (delay J i result+1+n) := by
  have nx := v.top.next.trans r.next
  refine ⟨nx,?_⟩
  intro o T u f d c b l _ y₀ q₀
  have pr : M.prize T u (g.val j) (secondVal result a (g.val j)) := e.rightPrize nx q₀
  have z₁ : Deferred J o T f₁ :=
    .inl (paid_win (fun _ => t.symm ▸ c) m.toExport d.bank
      (m.agree.later (r.next.trans f)) (Award.smaller (Award.swap pr) l) z.swap)
  have a₁ := r.paid o T u f d.bank d.safe l y₀ pr (fun _ => b) z₁
  have a₂ := frozen_one e.mat e.earlier.mem y b
  have a₃ := purse_init (o:=o) (T:=T) e.atPoint h.port v
  have a₄ := e.charged (a₀:=box.log w₀.base) x y b
  have a₅ := scale_fee J i
  rw [reportAt,t,show (w₀.reset p).base = w₀.base from rfl,
    show (w₀.reset p).row = w₀.row from rfl] at a₁
  simp only [escrow,dispatchCost,add_mul,one_mul];omega

end Issued
end Pass
end NR15.WP
