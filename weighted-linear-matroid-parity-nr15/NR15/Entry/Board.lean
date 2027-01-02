import NR15.Upper.Holdings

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


structure Board (J : Zone D₀ X) (g : Book R V A sens) (s : Front.State F X)
    (l : Log F) : Prop where
  mat : Match J g
  fit : Fit g s
  log : ∀ i, i ∈ l.used ↔ J.top.cut ≤ i ∧ i ∈ g.domain
  copy : ∀ i ∈ l.used, col (g.file i).1 = l.data i
  zero : ∀ i < M.tickets, J.top.cut ≤ i → i ∉ g.domain → g.tag i = 0

namespace Board
variable (e : Board J g s₀ a₀)
include e

theorem fresh_iff (z : i < M.tickets) (x : ticket x₁ = i) :
    fresh s₀ x₁ = true ↔ Fresh J.top a₀ i := by
  have eq : limit s₀ = J.top.cut := by rw [limit,e.fit.mode];exact e.mat.hi
  rw [Front.fresh,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,x,e.fit.key,eq]
  constructor
  · rintro ⟨h,w⟩
    refine ⟨h,fun u => ?_⟩
    rw [e.mat.tag _ ((e.log _).mp u).2,Level.extra h] at w
    have s := J.top.sep
    omega
  exact fun ⟨h,w⟩ => ⟨h,e.zero _ z h (fun a => w ((e.log _).mpr ⟨h,a⟩))⟩

theorem read (h : Letter J.top p x₁ a) (v : a₀.Same x₁)
    (w : ¬Fresh J.top a₀ (ticket x₁)) :
    ticket x₁ ∈ g.domain ∧ g.val (ticket x₁) = a := by
  rcases lt_or_ge (ticket x₁) J.top.cut with l|l
  · have u : ticket x₁ < g.hi := by rwa [e.mat.hi]
    have t := g.tiles _ (h.before l).1 u
    exact ⟨t,(g.genuine _ t u).2.2.2.trans (h.before l).2⟩
  have t : ticket x₁ ∈ a₀.used := by_contra fun z => w ⟨l,z⟩
  have u := ((e.log _).mp t).2
  have y := (e.mat.ready.shown _ u (e.mat.hi.symm ▸ l)).eq
  rw [e.mat.hi,e.copy _ t,v t] at y
  exact ⟨u,y.symm.trans (h.after l).eq⟩

theorem install (h : Letter J.top p x₁ a) (w : Fresh J.top a₀ (ticket x₁)) :
    EndAt g.zone a (measured s₀ x₁) := by
  have x : Only R g.hue a (kind x₁) := by rw [e.mat.hue,h.kind];exact h.pure
  have y : ShowAt g.zone (vec (col x₁)) a := by
    intro j z
    have l := (mem_pane.mp z).2.2
    change j < g.hi at l
    rw [e.mat.hi] at l
    exact (ite_eq_left (e:=0) (t:=vec (col x₁) j) l).symm.trans (congrFun (h.after w.1).eq j)
  have t := (e.fresh_iff h.small rfl).mpr w
  have u : Window R V g.hue g.lo g.hi (Front.slab s₀) := by
    rw [Front.slab,e.fit.mode];exact g.window
  have v := (Front.install u x y t).2
  rw [assign,ite_eq_left t,Front.tip,save,Front.cell] at v
  simpa [Book.zone] using v
end Board

structure Extends (g g' : Book R V A sens) : Prop where
  sub : g.domain ⊆ g'.domain
  size : g'.count = g.count
  val : ∀ i ∈ g.domain, g'.val i = g.val i
  tag : ∀ i ∈ g.domain, g'.tag i = g.tag i

theorem Extends.dir (e : Extends g g₁) (v : Directory J g a₀ p idx) :
    Directory J g₁ a₀ p idx := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [e.size];exact v.sent.ok
  · rw [e.size];exact v.sent.label
  intro i h
  obtain ⟨w,t,y,u⟩ := v.kept _ h
  exact ⟨e.sub w,e.sub t,by rw [e.tag _ w,y],u⟩

end Pass
end NR15.WP
