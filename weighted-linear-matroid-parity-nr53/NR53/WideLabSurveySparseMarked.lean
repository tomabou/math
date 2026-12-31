import NR53.PageBudget
import NR53.WideLabSurveyOpen
import NR53.PageReproduce
import NR53.PageSparseClock
import NR53.PageSparseCells
import NR53.PageSparseCost
import NR53.PageSparseMarked

/-! Run compression for an exposed postorder with general leaves. -/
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
open Phys.Bands
namespace Pages

section
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}
open Replace
variable {z' : Record F} {i₀ : Fin x.width}

section
variable {K : Form F (Fin n → F)}

theorem survey_fee_diff (v : Source f x e s z) (u : Survey x e s π K Z)
    (l : Slice z.1.1 d k) (a : j ≤ len d k) :
    (x.flags (cut d k+j)).2.2.1 - (x.flags (cut d k)).2.2.1 =
      (x.session e).elapsed (cut d k) j := by
  have h := l.upper
  rw [l.add] at h
  have c := l.lower
  have m := v.survey_elapsed u l (t:=j) (by omega)
  unfold key at m
  rw [v.fee _ l.page _ (by omega) (by omega),v.fee _ l.page _ c (by omega)] at m
  exact m

theorem survey_fee_next (u : Survey x e s π K Z) (v : o+j < x.count) :
    (x.session e).elapsed o (j+1) =
      (x.session e).elapsed o j + (x.flags (o+j)).2.2.2.1 := by
  obtain ⟨_,_,a⟩ := u.point v
  rw [Session.elapsed,sum_range_succ,← a.length];rfl

end

/-! Run compression for an exposed postorder with general leaves. -/
section
variable (v₀ : OpenInput lit x U)

include v₀

theorem survey_decoded_at (a : o < x.count) :
    decoded (draft x (update lit x)) o = x.newFlags o := by
  let b := update lit x
  have r := v₀.result.1
  obtain ⟨d,j,m,l⟩ := owner r.partition v₀.source.last a
  have f := r.correct.pin _ d _ m
  rw [← l] at f
  change (b.2.2.1.1 (assign b.1 x.count o)).1 = (x.newFlags o).1 at f
  rw [decoded]
  change ((b.2.2.1.1 (assign b.1 x.count o)).1, (fun _ => 0), (x.flags o).2.2.1 - x.spent o,
    (x.flags o).2.2.2.1,(x.flags o).2.2.2.2) = x.newFlags o
  rw [f,Job.newFlags,tab_in _ _ a,Job.actions,tab_in _ _ a]

theorem survey_read_at (a : o < x.count) (i : Fin x.width) :
    readCell (draft x (update lit x)) o i.val = x.newCols o i.val := by
  let b := update lit x
  let k := assign b.1 x.count o
  obtain ⟨_,_,u,_⟩ := v₀.licensed
  have r := v₀.result.1
  obtain ⟨d,j,m,l⟩ := owner r.partition v₀.source.last a
  change o = cut b.1 k+j at l
  have e := survey_fee_diff v₀.source u (r.partition.walk k d) m
  have w := survey_fee_next (o:=cut b.1 k) (j:=j) u (by rwa [← l])
  have h := r.correct.column _ d _ m i
  change Delayed.query b.2.2.1 k i.val ((x.session _).timeAt (cut b.1 k) j)
    ((x.session _).timeAt (cut b.1 k) (j+1)) =
    rectangle x.count x.width x.newCols (cut b.1 k+j) i.val at h
  rw [Session.timeAt,Session.timeAt,w,← e,← l,rectangle_in _ a i.isLt,two_mul,two_mul] at h
  exact h

theorem survey_reproduce : packet (draft x (update lit x)) = x.refreshed := by
  have q : tab (0,(fun _ => 0),0,0,fun _ => false) x.count
      (decoded (draft x (update lit x))) = x.newFlags := by
    funext j
    by_cases b : j < x.count
    · rw [tab_in _ _ b]
      exact survey_decoded_at v₀ b
    rw [tab_out _ _ (le_of_not_gt b),Job.newFlags,tab_out _ _ (le_of_not_gt b)]
  have y : rectangle x.count x.width (readCell (draft x (update lit x))) = x.newCols := by
    funext j i
    by_cases b : j < x.count
    · by_cases h : i < x.width
      · rw [rectangle_in _ b h]
        exact survey_read_at v₀ b ⟨i,h⟩
      simp only [Job.newCols,rectangle,tab_in _ _ b,tab_out _ _ (le_of_not_gt h)]
    simp only [Job.newCols,rectangle,tab_out _ _ (le_of_not_gt b)]
  exact congrArg₂ (fun d e => (x.count,(x.width,d),e)) q y

end

end

/-! Run compression for an exposed postorder with general leaves. -/
namespace Compressed
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}
open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}

section
variable {K : Form F (Fin n → F)}

theorem survey_price_clock (u : Survey x e s π K Z)
    (h : ∀ j ≤ len d k, cut d k+j < x.count) :
    Streak.Clock ((x.session e).timeAt (cut d k)) (len d k) := by
  refine ⟨by simp [Session.timeAt,Session.elapsed],fun t v => ?_⟩
  obtain ⟨_,_,a⟩ := u.point (h t v)
  have b := a.pos
  simp only [Session.timeAt,Session.elapsed,sum_range_succ]
  omega

theorem survey_slot_at (u : Survey x e s π K Z)
    (v : Source f x e s z) (l : Slice z.1.1 d k)
    (a : j ≤ len d k) (g : cut d k+j < x.count) :
    let o := cut d k+j
    twice ((x.flags o).2.2.1 - (x.flags (cut d k)).2.2.1) =
      (x.session e).timeAt (cut d k) j ∧
    twice ((x.flags o).2.2.1 - (x.flags (cut d k)).2.2.1 + (x.flags o).2.2.2.1) =
      (x.session e).timeAt (cut d k) (j+1) := by
  dsimp only
  rw [survey_fee_diff v u l a,Session.timeAt, Session.timeAt,survey_fee_next u g,two_mul,two_mul]
  exact ⟨rfl,rfl⟩

end

/-! Run compression for an exposed postorder with general leaves. -/
set_option maxHeartbeats 850000 in

theorem survey_exact_cover (v : OpenInput lit x U) :
    Covered (draft x (update lit x)) := by
  intro o h i d g
  change o < x.count at h
  let b := update lit x
  let y := draft x b
  let k := assign b.1 x.count o
  have r := v.result.1
  obtain ⟨c,j,m,l⟩ := owner r.partition v.source.last h
  change k < b.1.1 at c
  change j ≤ len b.1 k at m
  change o = cut b.1 k + j at l
  obtain ⟨_,_,u,_⟩ := v.licensed
  have p := r.partition.walk k c
  have z (a) (w : a ≤ len b.1 k) : cut b.1 k + a < x.count :=
    valid_index r.partition v.source.last c w
  have clock := survey_price_clock u z
  have e (a) (w : a ≤ len b.1 k) := survey_slot_at u v.source p w (z a w)
  have f := e j m
  dsimp only at f
  rw [← l] at f
  let t := (b.2.2.1.2 i k).1
  have q : Streak.Slot ((x.session (Equiv.refl (Fin x.width))).timeAt (cut b.1 k)) t j := by
    unfold Streak.Slot
    dsimp only [b]
    rw [← f.1,← f.2]
    change i ≠ (b.2.2.1.1 k).1 at d
    change Delayed.query b.2.2.1 k i
      (twice ((x.flags o).2.2.1 - (x.flags (cut b.1 k)).2.2.1))
      (twice ((x.flags o).2.2.1 - (x.flags (cut b.1 k)).2.2.1 + (x.flags o).2.2.2.1)) ≠ 0 at g
    unfold Delayed.query at g
    rw [ite_eq_right d] at g
    exact of_not_not fun h => g (ite_eq_right h)
  refine ⟨c,?_⟩
  change cut b.1 k + Bisect.boundary (test y k i) x.count = o
  refine (congrArg (cut b.1 k + ·) (detect (p:=test y k i) (by omega : j ≤ x.count) m clock q ?_ ?_)).trans l.symm
  · intro a w
    dsimp only [test,y,draft,t,b]
    rw [ite_eq_left (decide_eq_true w),← (e a w.le).2]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_le]
  intro a w
  exact ite_eq_right (show ¬ decide (a < len y.2.1 k) = true from fun h => (not_lt_of_ge w) (of_decide_eq_true h))

/-! Run compression for an exposed postorder with general leaves. -/
theorem survey_output_cells (v : OpenInput lit x U) :
    cells (draft x (update lit x)) = x.newCols :=
  (recover (survey_exact_cover v)).trans (congrArg Prod.snd (congrArg Prod.snd (survey_reproduce v)))

/-! Run compression for an exposed postorder with general leaves. -/
theorem survey_paid_restored (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) :
    Paid F (fun i => draft (bare (a i).2) (update (a i).1 (a i).2))
      (fun i => (a i).2.newCols)
      (fun i => limit (a i).2 (4*(rowSet (a i).2.width (a i).1).card + 2 + (Z i).length)) := by
  apply ((paid_cells (fun i => draft (bare (a i).2) (update (a i).1 (a i).2))).congr
    (fun i => (bare_cells _ _).trans (survey_output_cells (w i)))).mono
  intro i
  unfold cellTime length seekTime limit
  dsimp only [draft,bare]
  rw [Nat.cast_mul]
  have m := (w i).result.2
  gcongr

/-! Run compression for an exposed postorder with general leaves. -/
theorem survey_marked_count (v : OpenInput lit x U) : (marked x).1 = U.length := by
  obtain ⟨_,_,u,_⟩ := v.licensed
  exact ((enumerate_spec x.changed x.width).named (P:=U.toFinset)
    (fun i => by rw [List.mem_toFinset]; exact (u.readable.flip i).symm)
    (List.toFinset_card_of_nodup u.unique)).1

end Compressed

end Pages

end NR53.Postorder.Split
