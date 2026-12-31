import NR53.WideLabUpperEvidence
import NR53.CableStored

/-! Laminarity and stable pivot positions across an entire run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder
open Finset Matrix Module Skew Wedge Wedge.Spin Nested
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {o j t : ℕ}
variable {x : Job F} {e : I ≃ Fin x.width}
  {Δ : Set I} {Z W : List I} {K A : Form F (I → F)} {π p s : I → ℤ}
  {α : Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
open Replace
variable {y : Job F} {g : I ≃ Fin y.width} {cut len : ℕ → ℕ} {lag : Grid ℤ}
  {k b : ℕ} {a i : I}
namespace Runs

section
variable (h : Runs x e y g cut len lag)

section

include h

theorem survey_masks (d : Survey x e s π K Z) : y.shape.Sound := by
  obtain ⟨L,b⟩ := d.span
  apply sound (e:=g) (L:=L)
  constructor
  · intro o _ t i w
    exact b.inside _ (Nat.zero_le _) (h.top t) _ ((h.zone t i).mp w)
  · intro o _ t
    obtain ⟨i,v,w⟩ := b.active _ (Nat.zero_le _) (h.top t)
    obtain ⟨j,c⟩ := h.old _ t
    have u := (c.pin _ le_rfl).symm.trans v
    have r : j = i := e.injective (Fin.ext u)
    subst i
    exact ⟨j,c.pinKey,(h.zone t _).mpr w⟩
  intro i j _ a w
  rcases b.nested _ _ (Nat.zero_le _) (h.order a w) (h.top w) with p|p
  · exact .inl (fun l v => (h.zone w _).mpr (p _ ((h.zone (a.trans_lt w) l).mp v)))
  exact .inr (fun l v d => p _ ((h.zone (a.trans_lt w) l).mp v) ((h.zone w _).mp d))

theorem survey_increasing (d : Survey x e s π K Z)
    (w : k < y.count) (t : j < len k) (i : I)
    (f : (x.session e).group (cut k+j) i) :
    (x.session e).group (cut k+(j+1)) i := by
  obtain ⟨a,u⟩ := h.old _ w
  obtain ⟨b,_,v⟩ := d.point (u.old _ t.le)
  obtain ⟨c,_,l⟩ := d.point (u.old _ t)
  have m : b = a := e.injective (Fin.ext (v.pivot.symm.trans (u.pin _ t.le)))
  have n : c = a := e.injective (Fin.ext (l.pivot.symm.trans (u.pin _ t)))
  subst b c
  obtain ⟨L,z⟩ := d.span
  have t₀ := z.nested (cut k+j) _ (Nat.zero_le _) (by omega : cut k+j ≤ cut k+(j+1))
    (u.old _ t)
  exact (l.area i).mp ((t₀.resolve_right (fun p => p _ v.held l.held)) i ((v.area i).mpr f))

theorem survey_steady (d : Survey x e s π K Z)
    (m : Reuses x e s Z y.count cut len) (w : k < y.count) :
    ∃ a, Steady (x.session e) (cut k) (len k) a := by
  obtain ⟨_,a,v⟩ := d.point (h.entry w)
  obtain ⟨j,u⟩ := h.old _ w
  refine ⟨a,?_,fun _ t i => h.survey_increasing d w t i⟩
  intro l t
  obtain ⟨_,b,q⟩ := d.point (u.old l t)
  have r := u.pin 0 (Nat.zero_le _)
  rw [Nat.add_zero] at r
  have y := q.same v ((u.pin l t).trans r.symm)
    (fun i b => h.flips k w i ((d.readable.flip i).mpr b) l t)
  have c := m k w l t a b v.selected q.selected y.symm
  exact c.symm ▸ q.toSignal

end

/-! The old point and its final row give the run timetable. -/
section

include h

theorem survey_upper (d : Survey x e s π K Z) (w : k < y.count) :
    Proportional ((y.session g).input k) ((x.session e).input (cut k+len k)) :=
  (d.line (h.top w)).compare (d.readable.feed d.masks)
    ((h.readable d.readable).feed (h.survey_masks d)) (h.top w) w (h.zone w) (h.past w)

theorem survey_data (d : Survey x e s π K Z) (w : k < y.count) :
    ∃ c : F, c ≠ 0 ∧ Delayed.data (y.together lag) k =
      c • Adaptive.data (x.session e).arg (cut k+len k) := by
  obtain ⟨c,n,b⟩ := (h.survey_upper d w).factor
  refine ⟨c,n,?_⟩
  funext j
  by_cases r : j < x.width
  · obtain ⟨i,f⟩ := e.surjective ⟨j,r⟩
    have q := (h.axes i).trans (show (e i).val = j from congrArg Fin.val f)
    have l := b i
    change Adaptive.data y.arg k (g i).val =
      c * Adaptive.data x.arg (cut k+len k) (e i).val at l
    rw [q,← h.axes i,q] at l
    exact l
  have t : ¬ j < y.width := h.width.symm ▸ r
  change rectangle y.count y.width y.vectors k j =
    c * rectangle x.count x.width x.vectors (cut k+len k) j
  simp [rectangle,tab,w,h.top w,r,t]

theorem survey_spent (d : Survey x e s π K Z) (w : k < y.count) :
    y.spent k = x.spent (cut k) := by
  obtain ⟨X,_,_,n,m,_⟩ := d.line (h.top w)
  have z : Exactly {i | i ∈ Z} {i | (x.archive e).zone (cut k) i} X := by
    intro i
    rw [m i]
    exact and_congr_left (fun v => h.flips _ w i ((d.readable.flip i).mpr v) _ le_rfl)
  exact ((h.readable d.readable).sum n (o:=k)
    (fun i => (m i).trans (and_congr_left' (h.zone w i).symm))).trans
    (d.readable.sum n z).symm

theorem survey_schedule (d : Survey x e s π K Z) (w : k < y.count) :
    Timetable (x.session e) (cut k) (len k) ((y.together lag).1.2.2.1 k) := by
  have u : (y.together lag).1.2.2.1 k = (y.actions k,lag k) :=
    by simp only [Job.together,tab_in _ _ w]
  have v (x : Job F) (o : ℕ) (m : o < x.count) :
      x.actions o = ((x.flags o).2.2.2.2,(x.flags o).2.2.1 - x.spent o,
        (x.flags o).2.2.2.1) := tab_in _ _ m
  rw [u]
  constructor
  · change (y.actions k).1 = (x.actions (cut k+len k)).1
    rw [v _ _ w,v _ _ (h.top w)]
    exact h.area _ w
  · change (y.actions k).2.1 = (x.actions (cut k)).2.1
    rw [v _ _ w,v _ _ (h.entry w),h.start k w,h.survey_spent d w]
  · change (y.actions k).2.2 = _
    rw [v _ _ w]
    exact h.length _ w
  · exact h.delay _ w

end

end

/-! Get each expanded price and coefficient from the common table. -/
section
variable (h : Runs x e y g cut len lag)
  (d : Survey x e s π K Z)
  (m : Reuses x e s Z y.count cut len)

include h d m

theorem survey_partitioned : Partitioned (x.session e) (y.together lag) cut len :=
  ⟨h.width,h.initial,h.zero,h.last,h.next,
    fun _ w => ⟨w,h.survey_schedule d w,(tab_in (fun _ => 0) (fun k => (y.flags k).2.1) w).trans (h.bid _ w),h.survey_data d w⟩,fun _ w => h.survey_steady d m w⟩

theorem survey_charge (i : I) :
    (y.collect lag).2 (e i).val = x.solve.2.1 (e i).val := by
  have u := (h.survey_partitioned d m).terminal.price i
  have v := x.success.2
  rw [v]
  rw [Job.collect]
  split
  next f =>
    have q : (y.together lag).1.1 = 0 := f
    have a := (Delayed.success (y.together lag)).2
    rw [q] at a
    rw [a] at u
    exact u
  · exact u

theorem survey_address (w : k < y.count) (u : j ≤ len k) :
    ((y.collect lag).1.1 k).1 = (x.session e).address (cut k+j) := by
  rw [Job.collect,ite_eq_right (by omega : y.count ≠ 0)]
  exact (h.survey_partitioned d m).pinAt w u

theorem survey_read (w : k < y.count) (u : j ≤ len k) (i a : I)
    (v : (x.session e).address (cut k+j) = (e a).val) :
    Delayed.query (y.collect lag).1 k (e i).val
      ((x.session e).timeAt (cut k) j) ((x.session e).timeAt (cut k) (j+1)) =
      (x.session e).vector (cut k+j) a i := by
  rw [Job.collect,ite_eq_right (by omega : y.count ≠ 0)]
  exact (h.survey_partitioned d m).query w u i a v

end

end Runs

end NR53.Postorder
