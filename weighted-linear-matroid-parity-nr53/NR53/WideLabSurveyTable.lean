import NR53.WideLabSurveyOutput
import NR53.NotchData
import NR53.NotchCompute

/-! Each page with a common old key supplies a valid elapsed time and delay. -/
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
variable {δ : ℝ} {K : Form F (Fin n → F)}

section

namespace Outline
variable (v : Outline x e s w)
include v

theorem survey_shared (d₀ : Survey x e s π K Z) (y : Slice w d k) :
    ∃ j, SameKey (x.archive e) (cut d k) (len d k) j := by
  have u := y.upper
  rw [y.add] at u
  have a := v.limit y.page
  have l (i) (z : i ≤ len d k) : cut d k + i < x.count := by omega
  obtain ⟨j,_,h⟩ := d₀.point (show cut d k < x.count by omega)
  have b (i) (z : i ≤ len d k) : (x.flags (cut d k+i)).1 = (e j).val :=
    (v.pin _ y.page _ (y.lower.trans (Nat.le_add_right _ _)) (by omega)).trans
      ((v.pin _ y.page _ y.lower (by omega)).symm.trans h.pivot)
  refine ⟨j,l,b,?_⟩
  intro i z
  obtain ⟨j',_,q⟩ := d₀.point (l i z)
  have f : j' = j := e.injective (Fin.ext (q.pivot.symm.trans (b _ z)))
  exact f ▸ q.unit

end Outline

namespace Source
variable (v : Source f x e s z)
  (u : Survey x e s π K Z) (q : Slice z.1.1 d k)
include v u q

theorem survey_elapsed (a : t ≤ len d k + 1) :
    f.time (key (z,d) k,cut d k+t) - f.time (key (z,d) k,cut d k) =
      (x.session e).elapsed (cut d k) t := by
  induction t with
  | zero => simp [Session.elapsed]
  | succ t ih =>
    have m := q.upper
    rw [q.add] at m
    have b : cut d k+t < stop z.1.1 (d.2 k).1 := by omega
    obtain ⟨_,_,e₀⟩ := u.point (b.trans_le (v.limit q.page))
    have e₁ := v.duration _ q.page _ (q.lower.trans (Nat.le_add_right _ _)) b
    rw [← Nat.add_assoc,Session.elapsed,sum_range_succ]
    rw [← e₁.trans e₀.length]
    have l := ih (by omega)
    unfold Session.elapsed at l
    rw [← l]
    simp only [key]
    ring

theorem survey_delay (c : Fin n) (a : t ≤ len d k + 1) :
    f.time (key (z,d) k,max (cut d k)
      (min (cut d k+t) (first (z,d) k (e c).val))) - f.time (key (z,d) k,cut d k) =
      (x.session e).delay (cut d k) t c := by
  induction t with
  | zero => simp [Session.delay]
  | succ t ih =>
    have m := q.upper
    rw [q.add] at m
    have b : cut d k+t < stop z.1.1 (d.2 k).1 := by omega
    obtain ⟨_,_,e₀⟩ := u.point (b.trans_le (v.limit q.page))
    have l := q.lower.trans (Nat.le_add_right _ t)
    have e₁ := v.duration _ q.page _ l b
    have u₀ := ih (by omega)
    unfold Session.delay at u₀ ⊢
    rw [sum_range_succ,← u₀]
    by_cases g : (x.session e).group (cut d k+t) c
    · have h := (v.member _ q.page _ l b c).mp ((e₀.area c).mpr g)
      change first (z,d) k (e c).val ≤ _ at h
      rw [ite_eq_left g,add_zero,min_eq_right h,min_eq_right (h.trans (by omega))]
    · have h := mt ((e₀.area c).mp ∘ (v.member _ q.page _ l b c).mpr) g
      change ¬ first (z,d) k (e c).val ≤ _ at h
      rw [ite_eq_right g,min_eq_left (by omega),min_eq_left (by omega),
        max_eq_right (by omega),max_eq_right (by omega),← Nat.add_assoc,← e₁.trans e₀.length]
      simp only [key]
      ring

end Source

end

/-! A partition into runs reads exactly the original session. -/
section

namespace Source
variable (v : Source f x e s z)
include v

theorem survey_old (u : Survey x e s π K Z)
    (g : Exact z.1.1 d) (b : k < d.1) :
    ∃ c, PackedOld (x.archive e) (cut d k) (len d k) c
      ((f.job (z,d)).archive (axes v d)) k := by
  have q := g.walk k b
  obtain ⟨c,a⟩ := v.toOutline.survey_shared u q
  refine ⟨c,a,b,fun _ => rfl,?_,?_⟩
  · change ((f.job (z,d)).flags k).1 = (e c).val
    rw [flags b]
    have r := a.pin 0 (Nat.zero_le _)
    rw [Nat.add_zero] at r
    exact (v.pivot_at q).trans r
  intro i
  change Replace.rows (f.job (z,d)).1 k (e i).val = _
  have l := (e i).isLt.trans_eq v.size.symm
  refine (rectangle_in (f.job (z,d)).1.2.2 b l).trans ?_
  change rectangle d.1 (width z.1.1) (f.field (z,d)) k (e i).val = _
  rw [rectangle_in _ b l]
  exact v.value q a i

end Source

namespace Source
variable (v : Source f x e s z) (u : Survey x e s π K Z)
include v u

theorem survey_runs (g : Exact z.1.1 d) :
    Runs x e (f.job (z,d)) (axes v d) (cut d) (len d) (f.lag (z,d)) := by
  refine ⟨?_,fun _ => rfl,g.zero,g.last.trans v.last,fun k b => (g.walk _ b).add,
    fun _ b => v.survey_old u g b,fun _ b => v.area g b,?_,?_,?_,?_,?_⟩
  · change (z.2.1,active z.1.1,z.2.2) = _
    rw [v.base,v.flips]
  · intro k b
    change k < d.1 at b
    rw [flags b]
    exact congrFun v.bid _
  · intro k b
    change k < d.1 at b
    rw [flags b]
    have q := g.walk _ b
    have m := q.upper
    rw [q.add] at m
    exact v.fee _ q.page (cut d k) q.lower (by omega)
  · intro k b
    change k < d.1 at b
    rw [flags b]
    change f.time (key (z,d) k,cut d (k+1)) - f.time (key (z,d) k,cut d k) = _
    rw [(g.walk k b).add]
    exact v.survey_elapsed u (g.walk _ b) le_rfl
  · intro k b i
    change k < d.1 at b
    have l := (e i).isLt.trans_eq v.size.symm
    simp only [Access.lag,plan,tab_in _ _ b,tab_in _ _ l,Access.waitAt]
    rw [(g.walk k b).add]
    exact v.survey_delay u (g.walk _ b) i le_rfl
  intro k b i m l a
  exact v.toOutline.constant (g.walk _ b) m a

theorem survey_prepared : Exact z.1.1 (table z.1.1) :=
  exact_table v.proper (v.toOutline.unique u.masks)

theorem survey_bound : fuel z.1.1 = pages z.1.1 + Z.length := by
  rw [fuel_eq]
  have h : live z.1.1 = x.shape.live := by
    rw [live,v.size,v.flips]
    rfl
  rw [h,u.live]

end Source

theorem Source.survey_account (v : Source f x e s z)
    (u : Survey x e s π K Z) :
    Split.account δ z.1.1 = charge δ x.width (pages z.1.1) Z.length := by
  have b := v.survey_bound u
  rw [fuel_eq] at b
  rw [Split.account,v.size,Nat.add_left_cancel b]

end

end NR53.Postorder.Split
