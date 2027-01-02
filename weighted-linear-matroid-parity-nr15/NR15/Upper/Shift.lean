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


theorem was (v : Advance g s₀ s₁ u) (e : Chief g s₁ j) : Chief g s₀ j :=
  (Chief.equiv v.start).mpr (v.sub ((Chief.equiv v.finish).mp e))

structure Shift (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w t : Point M Y) (s : Front.State F X) (i : ℕ) : Prop
    extends History J w.map t.map (box.log w.base) (box.log t.base) where
  retain : Retain w.row t.row
  high : ∀ j, i ≤ j → active t.row j = active w.row j
  spareKeys : ∀ j, j < M.tickets → j ∉ g.domain → active t.row j = false →
    Slot D₀ w.map j → Slot D₀ t.map j
  free : ∀ j, Chief g s j → j ≠ i → active t.row j = false →
    Slot D₀ w.map j → Slot D₀ t.map j

namespace Shift

theorem of (m : Match J g) (w : Motion J box w₀ w₁ i) (s : Front.State F X) (u : i ∈ g.domain) :
    Shift J g box w₀ w₁ s i :=
  ⟨w.toHistory,w.retain,w.high,fun _ h x => w.free _ h (fun y => x (y.symm ▸ u)),fun _ t => w.free _ (m.bound t.mem)⟩

theorem before (e : Shift J g box (w₀.change r₀) w₁ s₀ i) :
    Shift J g box w₀ w₁ s₀ i := ⟨e.toHistory,e.retain,e.high,e.spareKeys,e.free⟩

theorem after (e : Shift J g box w₀ w₁ s₀ i) (r : Reply F) :
    Shift J g box w₀ (w₁.change r) s₀ i := ⟨e.toHistory,e.retain,e.high,e.spareKeys,e.free⟩

theorem chain (e : Shift J g box w₀ w₁ s₀ i) (t : Shift J g box w₁ w₂ s₁ i)
    (h : Advance g s₀ s₁ u) : Shift J g box w₀ w₂ s₁ i :=
  ⟨e.toHistory.trans t.toHistory,e.retain.trans t.retain,
    fun j h => (t.high j h).trans (e.high j h),
    fun j c n f v => t.spareKeys j c n f (e.spareKeys j c n (t.retain.before f) v),
    fun j c n f v => t.free j c n f (e.free j (was h c) n (t.retain.before f) v)⟩

theorem over (e : Shift J g box w₀ w₁ s₀ i) (t : Shift J g box w₁ w₂ s₁ j)
    (h : Advance g s₀ s₁ u) (l : j < i) (x : ∀ k, Chief g s₁ k → k ≠ j) :
    Shift J g box w₀ w₂ s₁ i :=
  ⟨e.toHistory.trans t.toHistory,e.retain.trans t.retain,
    fun k h => (t.high k (l.le.trans h)).trans (e.high k h),
    fun j c n f v => t.spareKeys j c n f (e.spareKeys j c n (t.retain.before f) v),
    fun k c n f v => t.free k c (x _ c) f (e.free k (was h c) n (t.retain.before f) v)⟩

theorem up (e : Shift J g box w₀ w₁ s₀ i) (l : i ≤ j) (x : ¬Chief g s₀ i) :
    Shift J g box w₀ w₁ s₀ j :=
  ⟨e.toHistory,e.retain,fun k h => e.high k (l.trans h),
    e.spareKeys,fun k c _ => e.free k c (fun y => x (y ▸ c))⟩

theorem pool (e : Shift J g box w₀ w₁ s₁ i) (h : Advance g s₀ s₁ u)
    (v : Available J g s₀ w₀ i) (l : j < i) : Available J g s₁ w₁ j :=
  fun k c z y => e.free k c (z.trans_lt l).ne y (v _ (was h c) (z.trans l.le) (e.retain.before y))

theorem full (e : Shift J g box w₀ w₁ s₁ i) (h : Advance g s₀ s₁ u)
    (v : Available J g s₀ w₀ k) (x : ¬Chief g s₁ i) :
    Available J g s₁ w₁ k :=
  fun j c z y => e.free j c (fun r => x (r ▸ c)) y (v _ (was h c) z (e.retain.before y))
end Shift

theorem restrictPool (v : Available J g s₀ w₀ i) (l : j ≤ i) : Available J g s₀ w₀ j :=
  fun _ c z => v _ c (z.trans l)

theorem spare_down (v : Retain idx idx₁) (i) :
    spare J idx₁ i ≤ spare J idx i := by
  unfold spare;split
  next t => rw [ite_eq_left ⟨t.1,v.before t.2⟩]
  omega

theorem owed_down (v : Retain idx idx₁) (h : Advance g s₀ s₁ u)
    (e : j ∈ g.domain) : owed J s₁ idx₁ j ≤ owed J s₀ idx j := by
  unfold owed;split
  next t =>
    rw [ite_eq_left (was h (show Chief g s₁ j from ⟨e,t⟩)).fixed]
    exact Nat.mul_le_mul_left _ (spare_down v j)
  omega

end Pass
end NR15.WP
