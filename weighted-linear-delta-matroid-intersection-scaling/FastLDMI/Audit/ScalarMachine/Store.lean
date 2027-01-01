import FastLDMI.Audit.ScalarMachine.Memory

/-!
# Typed views of the filled slots

The same returned storage represents an ordinary array or, for bits,
a numerical mask. In particular a completed mask needs no filtering pass.
-/

namespace FastLDMI.Audit.ScalarMachine

open Numeric Numeric.Machine Steps Steps.Evaluation

variable {m : ℕ} {B : Type}

def ArrayView (t : Evaluation (Region m B)) (r : Evaluation (Fin m → B)) : Prop :=
  r.events = t.events ∧ ∀ i, t.value i = some (r.value i)

def MaskView (t : Evaluation (Region m Bool)) (r : Evaluation (Mask m)) : Prop :=
  r.events = t.events ∧ ∀ i, ∃ b, t.value i = some b ∧ (b = true ↔ i ∈ r.value)

/-- Any index can subsequently be read by fetching its initialized cell. -/
theorem array_fetch {t : Evaluation (Region m B)} {r : Evaluation (Fin m → B)}
    (h : ArrayView t r) (i : Fin m) (v : Evaluation B) :
    fires .read (r.value,i) v ↔ t.value i = some v.value ∧ v.events = [.fetch] := by
  change v = ⟨r.value i,[.fetch]⟩ ↔ _
  rw [h.2 i,Option.some.injEq]
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨e,w⟩; exact obs_ext e.symm w

theorem mask_fetch {t : Evaluation (Region m Bool)} {r : Evaluation (Mask m)}
    (h : MaskView t r) (i : Fin m) (v : Evaluation Bool) :
    fires .test (r.value,i) v ↔ t.value i = some v.value ∧ v.events = [.fetch] := by
  obtain ⟨b,w,e⟩ := h.2 i
  change ((v.value = true ↔ i ∈ r.value) ∧ v.events = [.fetch]) ↔ _
  rw [w,Option.some.injEq]
  exact and_congr ⟨fun a => Bool.eq_iff_iff.mpr (e.trans a.symm),fun a => a ▸ e⟩ Iff.rfl

theorem array_view_iff (p : Fin m → Evaluation B) (r : Evaluation (Fin m → B)) :
    ArrayView (numberFill p) r ↔ r = numberTable p := by
  obtain ⟨e,w⟩ := numberFill_view p
  constructor
  · rintro ⟨u,v⟩
    refine obs_ext ?_ (u.trans e.symm)
    exact funext fun i => Option.some.inj ((v i).symm.trans (w i))
  · rintro rfl; exact ⟨e,w⟩

theorem mask_view_iff (p : Fin m → Evaluation Bool) (r : Evaluation (Mask m)) :
    MaskView (numberFill p) r ↔ r = numberMask p := by
  obtain ⟨e,w⟩ := numberMask_slots p
  have z : MaskView (numberFill p) (numberMask p) := by
    refine ⟨e,fun i => ⟨_,w i,?_⟩⟩
    exact decide_eq_true_iff
  constructor
  · intro h
    apply obs_ext _ (h.1.trans e.symm)
    apply Finset.ext
    intro i
    obtain ⟨b,u,v⟩ := h.2 i
    obtain ⟨c,s,y⟩ := z.2 i
    have d : b = c := Option.some.inj (u.symm.trans s)
    subst c
    exact v.symm.trans y
  · rintro rfl; exact z

def tableAt (body : Fin m → Evaluation B → Prop) (old : Region m B)
    (r : Evaluation (Fin m → B)) : Prop :=
  ∃ t, fill body old t ∧ ArrayView t r

def maskAt (body : Fin m → Evaluation Bool → Prop) (old : Region m Bool)
    (r : Evaluation (Mask m)) : Prop :=
  ∃ t, fill body old t ∧ MaskView t r

theorem tableAt_iff (p : Fin m → Evaluation B) (old : Region m B)
    (r : Evaluation (Fin m → B)) :
    tableAt (fun i v => v = p i) old r ↔ r = numberTable p := by
  simp only [tableAt,fill_iff,exists_eq_left,array_view_iff]

theorem maskAt_iff (p : Fin m → Evaluation Bool) (old : Region m Bool)
    (r : Evaluation (Mask m)) :
    maskAt (fun i v => v = p i) old r ↔ r = numberMask p := by
  simp only [maskAt,fill_iff,exists_eq_left,mask_view_iff]

theorem table_iff (p : Fin m → Evaluation B) (r : Evaluation (Fin m → B)) :
    (∃ old, tableAt (fun i v => v = p i) old r) ↔ r = numberTable p := by
  simp only [tableAt_iff]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨fun _ => none,h⟩⟩

theorem mask_iff (p : Fin m → Evaluation Bool) (r : Evaluation (Mask m)) :
    (∃ old, maskAt (fun i v => v = p i) old r) ↔ r = numberMask p := by
  simp only [maskAt_iff]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨fun _ => none,h⟩⟩

end FastLDMI.Audit.ScalarMachine
