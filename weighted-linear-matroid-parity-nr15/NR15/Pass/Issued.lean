import NR15.Pass.Load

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

def Available (_J : Zone D₀ X) (g : Book R V A sens) (s : Front.State F X)
    (w : Point M Y) (i : ℕ) :=
  ∀ j, Chief g s j → j ≤ i → active w.row j = false → Slot D₀ w.map j

structure Entry (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (st : Back.Context F) (G : Finset ℕ)
    (s : Front.State F X) (i j : ℕ) (a : Col F) (f : Ref F) (k root : ℕ)
    (L : List (Action F)) : Prop where
  atPoint : At J g box root L w
  sync : Sync g s w.map
  src : SourceAt J g w st G i a
  pool : Available J g s w i
  query : Front.Query g s i j a f k

structure Issued (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (st : Back.Context F) (G : Finset ℕ)
    (s : Front.State F X) (i j : ℕ) (a : Col F) (f : Ref F) (k root : ℕ)
    (L : List (Action F)) (r : Measure.Answer F) (x : Film F) : Prop extends
    Entry J g box w st G s i j a f k root L where
  mat : Match J g
  step : Step g s i j a f k r
  known : coeff r ≠ 0 → Told J G j
  literal : x = selectFilm J s G st i

def diffOf (J : Zone D₀ X) (s : Front.State F X) (G : Finset ℕ) (j : ℕ)
    (r : Measure.Answer F) (x : Film F) : Back.Diff F :=
  ((J.cfg.total,J.cfg.high),Back.short x (cut r),col (cooked J s G j),coeff r)

def delay (J : Zone D₀ X) (i : ℕ) (r : Measure.Answer F) :=
  if coeff r = 0 then 0 else (side J.cfg.total (M.ink i)).1 / J.cfg.speed

def opening (g : Book R V A sens) (j : ℕ) :=
  if (g.file j).2 = 0 then 0 else g.weight j

namespace Issued
variable (e : Issued J g box w₀ stack G₀ s₀ i j a ref₀ k root L result f₀)
include e

theorem read : ClearFilm g f₀ i a := e.literal.symm ▸ (e.src.read e.mat e.sync.fit e.query.big.mem).1

theorem identified (v : active w₀.row i = true) : a = g.val i ∧ key f₀ = g.tag i := by
  rw [e.literal];exact (e.src.read e.mat e.sync.fit e.query.big.mem).2 v

theorem diff : ClearFilm g (Back.delta (diffOf J s₀ G₀ j result f₀)) i
    (secondVal result a (g.val j)) := by
  rw [diffOf,e.mat.shape.hi]
  exact Back.diff e.step e.read e.mat.shape.seen
    (fun y => (e.known y).hot e.mat e.sync.fit e.query.little.mem)

theorem cost : Back.spent (diffOf J s₀ G₀ j result f₀) / J.cfg.speed = delay J i result := by
  rw [Back.spent,delay]
  change (if coeff result = 0 then 0 else (side J.cfg.total (ink f₀)).1) / _ = _
  rw [e.read.ink,e.mat.ink];split <;> simp

theorem earlier : Carries g (fed g j) j (g.val j) := e.mat.ready.input e.query.little.mem
theorem track (f : Film F) :
    Back.earlier (w₀.state J (stack,0)) (sign J s₀ i j result G₀) f =
      stepJob s₀ (opening g j) (fed g j) f := by
  have y : Back.second (w₀.state J (stack,0)) (sign J s₀ i j result G₀) = fed g j := by
    change Back.sideCol J.cfg.high (Front.atId s₀ j) = _
    rw [e.mat.shape.hi,Front.atId,e.sync.fit.table];rfl
  rw [Back.earlier]
  rw [y]
  have l : J.cfg.width (fed g j) = g.weight j :=
    congrArg Prod.fst (e.mat.shape.panel e.earlier)
  change stepJob s₀ (if Front.tip s₀ j = 0 then 0 else J.cfg.width (fed g j)) _ f = _
  rw [e.sync.fit.tip,l];rfl

theorem front :
    Back.major (sign J s₀ i j result G₀) = i ∧
    Back.minor (sign J s₀ i j result G₀) = j := by
  change ticket (Front.atId s₀ i) = i ∧ ticket (Front.atId s₀ j) = j
  simp only [Front.atId,e.sync.fit.table]
  exact ⟨g.code _ e.query.big.mem,g.code _ e.query.little.mem⟩
end Issued

end Pass
end NR15.WP
