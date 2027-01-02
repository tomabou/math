import NR15.Pass.LeftFold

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

theorem beforeTrip (m : reverse result = true)
    (d : Pending J w₁.map (box.log w₁.base) f₁ (g.val j)) (t : idOf f₁ = j)
    (v : At J g box root L w₁) (w : w₀.map.Next w₁.map)
    (x : active w₁.row i = false) (s : Slot D₀ w₁.map i)
    (r : Spares J g s₀ w₁ i) :
    Trip J g box s₀ (Back.short f₀ (cut result)) f₁ (trim result a)
      (g.val j) i (g.weight i) w₁ root L := by
  obtain ⟨l,a,z⟩ := Back.peak e.step m
  exact ⟨v,e.sync.later w,(e.read.short (Back.lowCut e.step)).toCarries,
    e.query.colored.trim _,e.query.low.cap _,e.query.top.cap _,⟨l,(mem_pane.mp a).1,z⟩,
    Back.Past.all _ _ _ _ _,le_rfl,d,t.symm ▸ e.earlier.mem,s,x,r⟩

theorem lateTrip (m : reverse result = true)
    (d : Pending J p (box.log w₀.base) f₁ (g.val j)) (t : idOf f₁ = j)
    (v : Init J w₀.map p j) (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = false) (s : g.hi ≤ j) :
    Trip J g box s₀ (Back.short f₀ (cut result)) f₁ (trim result a)
      (g.val j) i (g.weight i) (w₀.reset p) root L := by
  refine e.beforeTrip m d t (e.atPoint.reset h.port v) v.top.next x
    (v.free i (e.mat.bound e.query.big.mem) e.query.lt.ne.symm
      (e.pool i e.query.big le_rfl x)) ?_
  intro l h u y z
  exact v.free l (e.mat.bound h.mem) (u.trans_le s).ne (e.pool _ h y.le z)

theorem earlyLeft (m : reverse result = true)
    (t : idOf f₁ = j) (v : Init J w₀.map p j)
    (b : Bound J g box root L j f₁ (w₀.reset p) w₁)
    (d : Saved J w₁.map (box.log w₁.base) f₁ (g.val j))
    (x : active w₀.row i = false) :
    Trip J g box s₀ (Back.short f₀ (cut result)) f₁ (trim result a)
      (g.val j) i (g.weight i) w₁ root L := by
  have z := b.high v.go e.query.lt
  have u := b.high v.go (Nat.lt_succ_of_lt e.query.lt)
  have k := (z.high _ le_rfl).trans x
  refine e.beforeTrip m d.pending t b.ready z.next k
    (u.free i (e.mat.bound e.query.big.mem) (Nat.ne_of_lt (Nat.lt_succ_self _)) k
      (e.pool _ e.query.big le_rfl x)) ?_
  intro l h _ y s
  exact z.free l (e.mat.bound h.mem) y.ne s (e.pool _ h y.le (z.retain.before s))

end Issued
end Pass
end NR15.WP
