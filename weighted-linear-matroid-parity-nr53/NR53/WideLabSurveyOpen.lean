import NR53.WideLabSurveyTable
import NR53.PageBudget

/-! Exact run compression from price continuity and rank certificates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}

section
variable {δ : ℝ} {K : Form F (Fin n → F)}

def Continuity (x : Job F) :=
  ∀ i, i+1 < x.count → (x.flags i).1 = (x.flags (i+1)).1 →
    (x.flags (i+1)).2.2.1 = (x.flags i).2.2.1 + (x.flags i).2.2.2.1

def Surveyed (x : Job F) (e : Fin n ≃ Fin x.width) (s : Fin n → ℤ)
    (Z : List (Fin n)) : Prop :=
  ∃ π K, Survey x e s π K Z ∧ Continuity x ∧
    ∀ (Y : Job F) (u₀ : Fin n ≃ Fin Y.width) (cut len : ℕ → ℕ) (lag : Grid ℤ),
      Runs x e Y u₀ cut len lag →
      MarkedRuns (x.archive e) s Y.count cut len →
      Reuses x e s Z Y.count cut len

theorem survey_result (v : Source f x e s z) (a : Surveyed x e s Z) :
    Done f x e s Z z (f.compute z) := by
  obtain ⟨π,K,u,_,r⟩ := a
  have l := v.survey_prepared u
  have y := v.survey_runs u l
  have c := v.toOutline.marked l
  exact ⟨rfl,l.count.trans_eq (v.survey_bound u),l,c,⟨_,y⟩,y.survey_stored u (r _ _ _ _ _ y c)⟩

end

/-! Run input with visible masks and general terminal responses. -/
section
open Phys.Bands
namespace Pages
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}
variable {K : Form F (Fin n → F)}

theorem continuous_time {U : List (Fin x.width)}
    (a : Surveyed x (Equiv.refl _) (sides lit x) U)
    (g : Bands.Compact x.width lit x.1) (b : j < (stops lit x).1)
    (v : prior (stops lit x) j ≤ k) (w : k ≤ (stops lit x).2 j) :
    readTime (storage lit x) j (k+1) - readTime (storage lit x) j k = (x.flags k).2.2.2.1 := by
  rw [fee b w]
  rcases w.eq_or_lt with rfl|w
  · simp [readTime,storage]
  rw [fee b w]
  obtain ⟨_,_,_,t,_⟩ := a
  have z : k+1 < x.count := Nat.lt_of_le_of_lt w (valid_end b).1
  rw [sub_eq_iff_eq_add,add_comm]
  exact t _ z (one_page g b v (Nat.le_succ _) w).2

structure OpenInput (lit : Mem Bool) (x : Job F) (U : List (Fin x.width)) : Prop where
  licensed : Surveyed x (Equiv.refl _) (sides lit x) U
  compact : Bands.Compact x.width lit x.1
  padded : Peel.Padded x.width x.1

theorem OpenInput.source (w : OpenInput lit x U) :
    Source (access F) x (Equiv.refl _) (sides lit x) (prepare lit x) := by
  have g := w.compact
  refine ⟨outline g,rfl,rfl,w.padded,?_,?_,?_,?_⟩
  · intro j b
    change j < (stops lit x).1 at b
    change (x.flags ((stops lit x).2 j)).1 = (x.flags (start (build lit x) j)).1
    rw [start_eq b.le]
    exact (one_page g b le_rfl (before_end b) le_rfl).2.symm
  · intro j b k _ r
    change j < (stops lit x).1 at b
    change k < stop (build lit x) j at r
    rw [stop_eq b] at r
    exact fee b (Nat.le_of_lt_succ r)
  · intro j b k v r
    change j < (stops lit x).1 at b
    change k < stop (build lit x) j at r
    change start (build lit x) j ≤ k at v
    rw [stop_eq b] at r
    rw [start_eq b.le] at v
    exact continuous_time w.licensed g b v (Nat.le_of_lt_succ r)
  intro j b k _ r i _
  change j < (stops lit x).1 at b
  change k < stop (build lit x) j at r
  rw [stop_eq b] at r
  have t := (Nat.le_of_lt_succ r).trans_lt (valid_end b).1
  change (sums x (k+1) i.val).2 - (sums x k i.val).2 =
    rectangle x.count x.width x.1.2.2 k i.val
  rw [at_next t,rectangle_in _ t i.isLt]
  exact add_sub_cancel_left _ _

theorem OpenInput.result (w : OpenInput lit x U) :
    Done (access F) x (Equiv.refl _) (sides lit x) U (prepare lit x) (update lit x) ∧
    (update lit x).1.1 ≤ 4 * (rowSet x.width lit).card + 2 + U.length := by
  have a := Split.survey_result w.source w.licensed
  exact ⟨a,a.bound.trans (Nat.add_le_add_right (stops_bound w.compact) _)⟩

theorem OpenInput.sound (w : OpenInput lit x U) :
    ((access F).job (assemble (prepare lit x))).shape.Sound := by
  obtain ⟨π,K,h,_⟩ := w.licensed
  exact (w.source.survey_runs h (w.source.survey_prepared h)).survey_masks h

theorem OpenInput.charge_le (w : OpenInput lit x U) (h : 0 < δ) :
    account δ (build lit x) ≤ charge δ x.width (4*(rowSet x.width lit).card+2) U.length := by
  obtain ⟨π,K,u,_⟩ := w.licensed
  have a := w.source.survey_account (δ:=δ) u
  change account δ (build lit x) = charge δ x.width (stops lit x).1 U.length at a
  rw [a]
  exact charge_mono h le_rfl (stops_bound w.compact) le_rfl

end Pages
end

end NR53.Postorder.Split
