import NR15.Pass.Left
import NR15.Pass.Both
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


def entitled (M : Model R V A) (T : Caps) (z : ℕ) :=
  (range z).filter (M.charged T)
def receipts (M : Model R V A) (g : Book R V A sens) (T : Caps)
    (s : Front.State F X) (z : ℕ) :=
  standing g s ∩ entitled M T z
def holdings (J : Zone D₀ X) (g : Book R V A sens) (T : Caps)
    (s : Front.State F X) (z : ℕ) :=
  ∑ j ∈ receipts M g T s z, score J j

def owed (J : Zone D₀ X) (s : Front.State F X) (idx : Index F) (j : ℕ) :=
  if minId s j = j then payback J idx j else 0

theorem owed_le : owed J s₀ idx j ≤ payback J idx j := by unfold owed;split <;> omega

theorem earned (h : Chief g s₀ i) (u : Fit g s₀)
    (m : M.charged T i) (l : i < k) :
    i ∈ receipts M g T s₀ k :=
  mem_inter.mpr ⟨(Chief.equiv u).mp h,mem_filter.mpr ⟨mem_range.mpr l,m⟩⟩

theorem funds_more (e : Advance g s₀ s₁ u) (l : i ≤ j) :
    holdings J g T s₁ i ≤ holdings J g T s₀ j :=
  sum_le_sum_of_subset (inter_subset_inter e.sub (filter_subset_filter _ (range_mono l)))

theorem funds_step (e : Advance g s₀ s₁ u) (l : i ≤ j) (h : Chief g s₀ k)
    (p : M.charged T k) (z : k < j) (n : i ≤ k ∨ minId s₁ k ≠ k) :
    holdings J g T s₁ i + score J k ≤ holdings J g T s₀ j := by
  have m := earned h e.start p z
  rw [holdings,holdings,←sum_erase_add _ _ m]
  refine Nat.add_le_add_right (sum_le_sum_of_subset ?_) _
  intro q w
  have y := mem_inter.mp w
  have a := mem_filter.mp y.2
  refine mem_erase.mpr ⟨?_,mem_inter.mpr ⟨e.sub y.1,mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp a.1).trans_le l),a.2⟩⟩⟩
  rintro rfl
  exact n.elim (mem_range.mp a.1).not_ge (fun v => v ((Chief.equiv e.finish).mpr y.1).fixed)

theorem mask_work (m : Match J g) (e : Advance g s₀ s₁ u) (v : Sync g s₁ p)
    (w : p.Next o) (b : M.bank o T) (f : Finance J g o T) :
    64*Front.used g s₀ s₁ + holdings J g T s₁ u ≤ holdings J g T s₀ u := by
  have h : receipts M g T s₁ u ⊆ receipts M g T s₀ u :=
    inter_subset_inter e.sub (Subset.refl _)
  have z : standing g s₀ \ standing g s₁ ⊆ receipts M g T s₀ u \ receipts M g T s₁ u := by
    intro i y
    obtain ⟨x,l⟩ := mem_sdiff.mp y
    have c := (Chief.equiv e.start).mpr x
    have p' := Front.retired_paid v e.start (f.sponsored m) w
      (show Funds o g.old g.color T by rw [m.old,m.col];exact Patron.funds b) y
    rw [m.ink] at p'
    have t : i < u := lt_of_not_ge fun s => l ((Chief.equiv e.finish).mp (e.sealed c s))
    exact mem_sdiff.mpr ⟨earned c e.start p' t,fun q => l (mem_inter.mp q).1⟩
  rw [holdings,holdings,← sum_sdiff h,e.invoice,Finset.mul_sum]
  refine Nat.add_le_add_right ((sum_le_sum ?_).trans (sum_le_sum_of_subset z)) _
  intro i _;rw [m.coin];unfold score;omega

end Pass
end NR15.WP
