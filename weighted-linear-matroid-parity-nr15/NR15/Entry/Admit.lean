import NR15.Entry.Cabinet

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


def addTime (s : Front.State F X) (x y : Head F) :=
  countReg s x + countReg (assign s x) y

structure Admitted (J : Zone D₀ X) (box : Station D₀ Z Y)
    (p : Atlas R V A) (c : Cabinet M sens Y)
    (x y : Head F) (a b : Col F) (g : Book R V A sens) (s : Front.State F X) : Prop where
  board : Board J g s (c.log.send J.top x y)
  sync : Sync g s p
  dir : Directory J g (box.log c.base) p c.row
  pool : Reserved J p s c.row
  front : s = assign (assign c.front x) y
  ia : ticket x ∈ g.domain
  ib : ticket y ∈ g.domain
  va : g.val (ticket x) = a
  vb : g.val (ticket y) = b
  eq : minId s = minId c.front
  bound : ∀ o T, Entries J.top o T x y →
    addTime c.front x y*M.scale + drawer J g T s c.row ≤
      drawer J c.book T c.front c.row + 2*M.scale + deposits J c.log c.row (ticket x) (ticket y)

theorem admit (e : SoundAt J box p c₀) (u : Inquiry J.top p c₀.log x₁ x₂ a b) :
    ∃ g s, Admitted J box p c₀ x₁ x₂ a b g s := by
  obtain ⟨g₁,r⟩ := e.board.add e.sync u.one u.known
  have y := u.other.push (x₁:=x₁) (fun t => (u.distinct t).elim) J.top
  obtain ⟨g₂,t⟩ := r.board.add r.sync u.two y
  have h : minId (assign (assign c₀.front x₁) x₂) = minId c₀.front := by
    rw [Board.unchanged,Board.unchanged]
  refine ⟨g₂,_,t.board,t.sync,t.dir (r.dir e.dir),?_,rfl,t.sub r.key,t.key,
    (t.val _ r.key).trans r.read,t.read,h,?_⟩
  · unfold Reserved;rw [h];exact e.pool
  intro o T z
  have w := r.pay e.board u.one c₀.row z.1
  have v := t.pay r.board u.two c₀.row z.2
  have l : (ticket x₂ ∈ (c₀.log.push J.top x₁).used) ↔ ticket x₂ ∈ c₀.log.used := by
    rw [Log.pushed];simp [Ne.symm u.distinct]
  have k : deposit J (c₀.log.push J.top x₁) c₀.row (ticket x₂) =
      deposit J c₀.log c₀.row (ticket x₂) := by simp only [deposit,Log.Fresh,l]
  rw [k] at v
  rw [addTime,add_mul,deposits]
  omega

theorem Reserved.later (v : Reserved J p s₀ idx) (x : Apart J.top.start p q) :
    Reserved J q s₀ idx :=
  fun i m h z y => x.keep _ (J.interval y m).2 (v _ m h z y)

theorem Reserved.move (v : Reserved J w₀.map s₀ w₀.row)
    (t : Dropped J g box w₀ G₀ s₀ i j w₁ G₁ s₁ root L n)
    (mat : Match J g) (r : Front.Returned g s₀ s₁ i j) :
    Reserved J w₁.map s₁ w₁.row := by
  intro k m h y
  have u := t.shift.retain.before y
  by_cases z : k ∈ g.domain
  · have c : Chief g s₁ k := ⟨z,h⟩
    exact t.shift.free k c (fun x => t.left (x ▸ c)) y (v _ m (was r.move c).fixed u)
  have l : k < g.count := by rwa [mat.size]
  exact t.shift.spareKeys k m z y (v _ m (r.order.fit.spare k l z) u)

end Pass
end NR15.WP
