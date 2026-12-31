import NR53.PinPolicy
import NR53.PinCost

/-! A valid new guide with the same partition. On an unchanged singleton it preserves the old preference. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}

section
open scoped Classical
namespace Shows
variable (s : Shows z g) (d : InputOK R z.1)

section

include s d

noncomputable def rep (s : Shows z g) (d : InputOK R z.1) (k : H) :=
  if t : E.full k then (s.when_full d k t).choose else g.pin k

theorem rep_spec (k : H) (t : E.full k) :
    let i := s.rep d k
    votes z (g.pin k).val = i.val+1 ∧ E.together k (R.ofAxis i) ∧
      E.row k i ≠ 0 ∧ (E.row k (R.hub k) ≠ 0 → R.hub (R.ofAxis i) = i) ∧
      (rowVotes z (g.pin k).val ≠ 0 → fitPin z (seenRow z) i.val = true) := by
  rw [rep,dite_eq_left t]
  exact (s.when_full d k t).choose_spec

theorem rep_val (k : H) (t : E.full k) :
    (s.rep d k).val = elected (votes z) (g.pin k).val := by
  simp [elected,(s.rep_spec d k t).1]

theorem belongs (k : H) (a : E.full k) : E.together k (R.ofAxis (s.rep d k)) :=
  (s.rep_spec d k a).2.1

theorem nonzero (t : E.full k) : E.row k (s.rep d k) ≠ 0 :=
  (s.rep_spec d k t).2.2.1

noncomputable def picked (s : Shows z g) (d : InputOK R z.1) : Guide E where
  pin k := if E.full k then s.rep d k else R.hub k
  group := by
    intro k l
    have pc (j : H) : E.together j (R.ofAxis (if E.full j then s.rep d j else R.hub j)) := by
      split
      · exact s.belongs _ _ ‹_›
      rw [R.own];exact E.eqv.refl _
    constructor
    · intro a
      have t := pc k
      rw [a] at t
      exact E.eqv.trans t (E.eqv.symm (pc l))
    intro m
    by_cases h : E.full k
    · rw [ite_eq_left h,ite_eq_left ((E.same m).mp h)]
      exact Fin.ext (by rw [s.rep_val d k h,s.rep_val d l ((E.same m).mp h),g.group.mpr m])
    rw [E.singleton m h]
  atPin := by
    intro k t
    rw [ite_eq_left t];exact s.nonzero d t

theorem prefer (_p : Prefer g) : Prefer (s.picked d) := by
  intro k t m a
  change (if E.full k then s.rep d k else R.hub k) = _
  rw [ite_eq_left t]
  have x := s.rep_spec d k t
  exact (x.2.2.2.1 a).symm.trans (congrArg R.hub (m _ x.2.1))

theorem sticky : Sticky (s.picked d) z.1.1.2 := by
  intro k t m r v
  have q : fitPin z (seenRow z) (R.hub k).val = true := by
    rw [s.ballot d,R.own]
    exact ⟨t,rfl,m,v⟩
  have y : rowVotes z (g.pin k).val ≠ 0 := by
    apply bucket_iff.mpr
    exact ⟨_,(R.hub k).isLt.trans_eq d.length.symm,q,by rw [s.pin,Guide.point,R.own]⟩
  have x := s.rep_spec d k t
  obtain ⟨_,h,⟨j,a,g₀⟩,_⟩ := (s.ballot d _).mp (x.2.2.2.2 y)
  have e := a.symm.trans (r j (by rw [a];exact x.2.1) g₀)
  change (if E.full k then s.rep d k else R.hub k) = _
  rw [ite_eq_left t]
  exact h.symm.trans (congrArg R.hub e)

end

/-! The new scalar record returns the new pivot, the same fullness and the same dark components. -/
section

include s d

theorem card_at (i : Fin n) :
    lookup (reselect z).1 (reselect z).2 i.val =
      ((((s.picked d).point i).val,if E.dark (R.ofAxis i) then 0 else 1,
        decide (E.full (R.ofAxis i))),0,0,0) := by
  have w : (R.hub (R.ofAxis i)).val < z.1.1.1 := by rw [d.length];exact Fin.isLt _
  have x (j : Fin n) : wideAt z j.val = decide (E.full (R.ofAxis j)) := by
    apply Bool.eq_iff_iff.mpr
    rw [s.full,decide_eq_true_eq]
  have e (j : Fin n) : rateAt z j.val = 0 ↔ E.dark (R.ofAxis j) := by
    rw [s.speed,Guide.velocity]
    split
    next a => exact iff_of_false (by decide) (fun f => g.still f a)
    split <;> simp_all
  change tab (zeroCard 0) z.1.1.1 (pinCard z (votes z)) (z.1.2.1 i.val) = _
  rw [d.hub,tab_in _ _ w,pinCard]
  simp only [x,s.pin,e,Guide.point,R.own,picked,decide_eq_true_eq]
  split
  next e => simp [s.rep_val d _ e]
  · simp

end

/-! Ratios cancel the normalization of each old equation. The selected pivot and every coefficient come from the same paid table. -/
section

include s d

theorem chosen_value (i : Fin n) (a : E.full (R.ofAxis i)) :
    chosenNorm z (votes z) i.val = E.row (R.ofAxis i) i /
      E.row (R.ofAxis i) (s.rep d (R.ofAxis i)) := by
  have t := s.belongs d _ a
  rw [chosenNorm,ite_eq_left ((s.full i).mpr a),s.pin,Guide.point,← s.rep_val d _ a,
    s.norm i a,s.norm _ ((E.same t).mp a)]
  simp only [Guide.normLine,Pi.smul_apply,smul_eq_mul,← E.agree t,← g.group.mpr t]
  exact mul_div_mul_left _ _ (inv_ne_zero (g.atPin a))

theorem quotient (i j : Fin n) (a : E.full (R.ofAxis i))
    (m : E.together (R.ofAxis i) (R.ofAxis j)) :
    (reselect z).1.2.2.2 i.val / (reselect z).1.2.2.2 j.val =
    E.row (R.ofAxis i) i / E.row (R.ofAxis i) j := by
  have u := (E.same m).mp a
  have h : s.rep d (R.ofAxis i) = s.rep d (R.ofAxis j) :=
    Fin.ext (by rw [s.rep_val d _ a,s.rep_val d _ u,g.group.mpr m])
  change tab 0 z.1.1.1 (chosenNorm z (votes z)) i.val /
      tab 0 z.1.1.1 (chosenNorm z (votes z)) j.val = _
  rw [tab_in _ _ (i.isLt.trans_eq d.length.symm),tab_in _ _ (j.isLt.trans_eq d.length.symm),
    s.chosen_value d i a,s.chosen_value d j u,← E.agree m,← h]
  exact div_div_div_cancel_right₀ (s.nonzero d a) _ _

theorem show_new : Shows (reselect z) (s.picked d) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [markAt,s.card_at d]
  · rw [wideAt,s.card_at d];exact decide_eq_true_iff
  · have m : (reselect z).1.2.1 i.val = (R.hub (R.ofAxis i)).val := d.hub i
    simp only [rateAt,wideAt,markAt,s.card_at d,m,Guide.velocity,Guide.active,
      Fin.val_inj,decide_eq_true_eq]
    split_ifs <;> first | rfl | grind [Resolution.inactive]
  simp only [factorAt,wideAt,markAt,s.card_at d,Fin.val_inj,decide_eq_true_eq,Guide.coeff]
  by_cases e : E.full (R.ofAxis i)
  · have t := E.atom ((s.picked d).atPin e)
    have l : ¬E.dark (R.ofAxis i) := fun u => E.inactive u e
    simp only [e,true_and,read,l,one_ne_zero,↓reduceIte]
    split
    next g₀ => exact (ite_eq_right (not_ne_iff.mpr g₀)).symm
    next _ => exact s.quotient d _ _ e t
  simp [e]

end

end Shows
end

/-! The extra pivot rule depends only on the actual map. It holds for every mathematical guide interpreting the same data. -/
theorem Shows.transfer {T : R.Resolution} {h : Guide T} {m : ℕ} (u : Shows z h)
    (s : Shows z g) (t : Sticky h m) : Sticky g m := by
  have same (a : H) : g.pin a = h.pin a := by
    have k := Fin.ext ((s.pin (R.hub a)).symm.trans (u.pin (R.hub a)))
    simpa [Guide.point,R.own] using k
  intro a f v b x
  have e : T.full a := by
    have r := (s.full (R.hub a)).symm.trans (u.full (R.hub a))
    rw [R.own] at r
    exact r.mp f
  have y : T.row a (R.hub a) ≠ 0 := by
    have r := s.norm (R.hub a) (by rw [R.own];exact f)
    have p := u.norm (R.hub a) (by rw [R.own];exact e)
    rw [R.own] at r p
    have w := r.symm.trans p
    intro d
    simp [Guide.normLine,d,x,g.atPin f] at w
  rw [same a]
  exact t _ e v (fun i q => b i (g.group.mp (by rw [same,same];exact h.group.mpr q))) y

/-! A deterministic scan with both pivot rules and a charged operation count. -/
theorem guided_scan [Fintype H] (d : InputOK R x) :
    ∃ E : R.Resolution, ∃ g : Guide E, Shows (guided x) g ∧ Prefer g ∧ Sticky g x.1.2 := by
  obtain ⟨E,g,s,p⟩ := ranked_scan d
  exact ⟨E,s.picked d,s.show_new d,s.prefer d p,s.sticky d⟩

theorem guided_map [Fintype H] (d : InputOK R x) :
    ∃ E : R.Resolution, ∃ g : Guide E, Shows (guided x) g := by
  obtain ⟨E,g,s,_⟩ := guided_scan d
  exact ⟨E,g,s⟩

theorem guided_sticky [Fintype H] (d : InputOK R x) (s : Shows (guided x) g) :
    Sticky g x.1.2 := by
  obtain ⟨E,h,t,_,u⟩ := guided_scan d
  exact t.transfer s u

end NR53.Front
