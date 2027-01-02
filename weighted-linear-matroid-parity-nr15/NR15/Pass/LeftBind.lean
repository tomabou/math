import NR15.Pass.Right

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


theorem prebind (h : Engine J g chan box tariff feed) (e : At J g box root L w₀)
    (x : Chief g s₀ j) (v : Sync g s₀ w₀.map) (d : Pending J w₀.map (box.log w₀.base) f₁ (g.val j))
    (y : idOf f₁ = j) (z : Back.lazy f₁ = true) (b : j < g.hi)
    (a' : active w₀.row j = false) (deck : Deck F) (lst : List (Back.Job F)) :
    ∃ t, March sens J tariff chan box deck w₀ (Back.bindAt (fed g j) f₁ :: lst) t lst 1 ∧
      Bound J g box root L j f₁ w₀ t ∧ Saved J t.map (box.log t.base) f₁ (g.val j) := by
  have u := h.mat.ready.input x.mem
  have c := v.named _ x.mem
  obtain ⟨q,r,t,k,l⟩ := (h.port.passive e.ok).combine e.desk M.dag
    (h.mat.number x.mem) d.number d.live c d.agree
  have m := connected l c d.agree d.live D₀.start
  have r₀ := e.dir.advance (History.only (m.1.up J.gap))
  have a₀ : Plain J q f₁ (g.val j) := by
    refine ⟨z,?_,?_,?_⟩ <;> rw [y]
    · exact Proofs.head h.mat x v.fit b
    · rw [←Proofs.real h.mat x.mem b];exact l.2.1.symm
    exact (g.genuine _ x.mem b).2.2.2.symm
  have saved : Saved J q (box.log w₀.base) f₁ (g.val j) :=
    ⟨d.next l.1,.inr (.inr a₀)⟩
  have s : Stocked J g (box.log w₀.base) q j f₁ :=
    ⟨x.mem,y.symm ▸ x.mem,l.2.1,g.val j,saved⟩
  let pt : Point M Y := ⟨q,Back.record w₀.row j f₁,w₀.base,r⟩
  refine ⟨pt,?_,⟨a',h.mat.bound x.mem,⟨h.port.later e.ok m.2,r₀.record s,k⟩,rfl,rfl,l.2.1,l.1,
    fun _ => retained l (active_key c d.live) (active_key d.agree d.live),h.port.cheaper e.ok m.2⟩,saved⟩
  rw [←Ready.key x.mem] at t
  refine Runs.emit (i:=0) (j:=0) ?_ rfl t
  change Back.bindAs _ (fed g j) f₁ _ = _
  rw [Back.bindAs,u.ticket];rfl

theorem vacant_through (v : Init J w₀.map p j)
    (m : Motion J box (w₀.reset p) w₁ i)
    (t : Bound J g box root L j f₁ w₁ w₂) (h : j < i) :
    Motion J box w₀ w₂ i := by
  have s := t.high (Motion.refl w₁) h
  have a := m.chain s
  refine ⟨(History.only v.top).trans a.toHistory,a.retain,a.high,?_⟩
  intro k l u y r
  have z : k ≠ j := fun b => Bool.false_ne_true (y.symm.trans (b.symm ▸ t.activated.1))
  exact a.free k l u y (v.free k l z r)

namespace Issued
variable (e : Issued J g box w₀ stack G₀ s₀ i j a ref₀ k root L result f₀)
include e

theorem leftGate (x : active w₀.row i = false) (y : active w₀.row j = false)
    (l : reverse result = true) (r : Measure.split result = false)
    (m : f₁ = J.cfg.target (fed g j)) :
    prompt J w₀ stack (sign J s₀ i j result G₀) =
      expect J w₀ stack 1 (if j < g.hi then
        [Back.bindAt (fed g j) f₁,stepJob s₀ (g.weight i) (Back.short f₀ (cut result)) f₁]
        else [stepJob s₀ (g.weight i) (Back.short f₀ (cut result)) f₁,Back.bindAt (fed g j) f₁])
        0 (blank F) := by
  have t := (e.read.short (Back.lowCut e.step)).toCarries
  have o : Back.openNode (sign J s₀ i j result G₀) ≠ true := Bool.eq_false_iff.mp r
  rw [e.leftAt x y l,Back.cutLeft]
  simp only [ite_eq_right o,e.second,e.borrow,e.earlier.ticket,e.later t,
    show (w₀.state J (stack,0)).1 = J.cfg from rfl,e.mat.shape.hi]
  rw [m];split <;> rfl
end Issued

end Pass
end NR15.WP
