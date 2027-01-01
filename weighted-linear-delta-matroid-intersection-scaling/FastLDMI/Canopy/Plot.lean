import FastLDMI.Canopy.Form
import FastLDMI.Canopy.Stages

/-! # Mapping the physical stages into the output tree -/
open Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {V K W : Type} [DecidableEq V] [DecidableEq W] {k : ℕ}
  {P : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j : V} {t : ℕ}

def tone (q : V → ℤ) (i : V) : Bool := decide (q i % 2 = 1)

def location (d : Slot W k) (q : V → ℤ) (s : Fin k → Event V K) (t : ℕ) (i : V) :=
  d.resolve (tone q i) (startAt s t i)

def plot (d : Slot W k) (q : V → ℤ) (s : Fin k → Event V K) : Diagram W k :=
  ⟨d,fun a => location d q s (a.val+1) (s a).hub,
    fun a b => decide (b ≤ a ∧ (s b).hub ∈ (s a).scope),
    fun a => tone q (s a).hub,fun a => (s a).len.toNat⟩

variable (d : Slot W k)

@[simp] theorem plot_d (q : V → ℤ) (s : Fin k → Event V K) : (plot d q s).d = d := rfl

theorem lower_resolve (q : V → ℤ) (s : Fin k → Event V K)
    (a : Fin k) (p : Bool) (i : Fin (k+1)) :
    (plot d q s).lower a (d.resolve p i) ↔ Below s a i := by
  cases i using Fin.lastCases
  · rw [Slot.resolve_last]
    simp [Diagram.lower,plot]
  next j =>
    rw [Slot.resolve_key]
    simp [plot,Below,Diagram.lower]

variable [Fintype V] [Field K] (w : Unroll.Path P D s)

def paint := (w.x k).q
abbrev grid := plot d (paint w) s
abbrev loc := location d (paint w) s

theorem commonTone (h : (w.x t).m i = (w.x t).m j) (l : t ≤ k) :
    tone (paint w) i = tone (paint w) j := by
  simp only [tone,paint,(w.valid k).parity (w.later h l le_rfl)]

theorem loc_eq (h : (w.x t).m i = (w.x t).m j) (l : t ≤ k) :
    loc d w t i = loc d w t j := by
  have u : names s t i = names s t j := by
    ext a
    simp only [mem_names]
    exact and_congr_right fun e => (w.step a).closed (w.later h e a.isLt.le)
  simp only [loc,location,commonTone w h l,startAt,u]

theorem loc_color (t : ℕ) (i : V) :
    (grid d w).color (loc d w t i) = tone (paint w) i := by
  unfold loc location startAt
  split
  next h =>
    let a := (names s t i).min' h
    have c : i ∈ (s a).scope := ((mem_names _).mp (min'_mem _ h)).2
    rw [Slot.resolve_key]
    refine ((grid d w).color_key a).trans ?_
    exact commonTone w (w.together (w.step _).hub c) a.isLt
  rw [Slot.resolve_last]
  exact (grid d w).color_center _

theorem loc_below (a : Fin k) (t : ℕ) (i : V) :
    (grid d w).lower a (loc d w t i) ↔ t ≤ a.val ∧ i ∈ (s a).scope :=
  (lower_resolve ..).trans (w.startAt_iff a i t)

theorem right : (grid d w).Right where
  valid _ := d.resolve_in _ _
  same i := loc_color d w (i.val+1) (s i).hub
  edge a b := by
    change decide (b ≤ a ∧ (s b).hub ∈ (s a).scope) ↔ a = b ∨
      (grid d w).lower a (loc d w (b.val+1) (s b).hub)
    rw [decide_eq_true_eq,loc_below]
    constructor
    · rintro ⟨l,h⟩
      rcases l.eq_or_lt with l|l
      · exact Or.inl l.symm
      exact Or.inr ⟨l,h⟩
    rintro (rfl|⟨l,h⟩)
    · exact ⟨le_rfl,(w.step _).hub⟩
    exact ⟨Fin.le_def.mpr (by omega),h⟩
  out i := by
    change (grid d w).lower i (loc d w (i.val+1) (s i).hub) = false
    simp [← Bool.not_eq_true,loc_below]

end FastLDMI.Harvest
