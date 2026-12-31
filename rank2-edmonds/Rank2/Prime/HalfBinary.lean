import Rank2.Prime.BinaryTwo

/-! The anchored table in the half case uses only two values per column. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
variable {p q : Fin m → Fin m}

def artinLabel (W : Cells m K) (r : Fin m → K) (i j : Fin m) := artin (pointLabel W r i j)

theorem artin_spokes (hs : Half W) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hc : Straight W) (hf : First W) (hm : HalfMagnitude W r) (ht : (2:K) = 0) :
    SideLabels W (Positive W) (artinLabel W r) (artinLabel W r) (fun _ _ => 1) := by
  refine ⟨hg,hs.separated,fun _ _ _ _ => one_ne_zero,?_,?_⟩
  · intro i j k _ hn hm e
    rw [artinLabel,artinLabel,pointLabel,pointLabel,hc.col hn hm e]
  intro i j k hi e g hn
  simp only [artinLabel,div_one,←artin_sub ht]
  rw [←artin_step ht,add_wedge hw hf hm ht hi e g (hs.shared e g hn)]

theorem active_two (hs : Half W) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hc : Straight W) (hf : First W) (hr : Reduced W p q) (hm : HalfMagnitude W r)
    (ht : (2:K) = 0) (hi : Positive W i) (hne : i ≠ k) :
    P W k i = 0 ∨ P W k i = r i := by
  apply artin_binary (hm.site i)
  have hh := artin_spokes hs hw hg hc hf hm ht
  by_cases e : Edge W i k
  · have hv := hh.offset hi e (hw.back (hr.on k)) (hr.off i) (hr.off (q k))
    simpa [artinLabel,pointLabel,hr.col,hr.row,artin] using hv
  have hv := hh.rigid hi (show Far W i k from ⟨hne,not_not.mp e⟩) (hr.off i)
  simpa [artinLabel,pointLabel,hr.col,artin] using hv

theorem inactive_clear (hs : Half W) (hw : Standard W) (hc : Spokes W (Off W))
    (hr : Reduced W p q) : Clear W := by
  intro k i hi hne
  by_cases e : Edge W i k
  · have g := hw.back (hr.on k)
    have hq : Off W (q k) := mt (hs.same g e).mp hi
    have hh := SideLabels.offset hc hi e g (hr.off i) (hr.off (q k))
    rw [centered_off hi,centered_off hq,hr.col,hr.col,hr.row,sub_zero,sub_zero,zero_div] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right e
  have hn : Far W i k := ⟨hne.symm,not_not.mp e⟩
  have hh := SideLabels.rigid hc hi hn (hr.off i)
  rw [centered_off hi,centered_off hi,hr.col] at hh
  exact hh

theorem half_binary (hs : Half W) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hc : Straight W) (ha : Angles W) (hf : First W) (hr : Reduced W p q)
    (hm : HalfMagnitude W r) (hu : ActiveRoots W p r) : Clear W ∧ Binary W r := by
  have hi := inactive_clear hs hw (off_spokes hs hw hg hc ha hf) hr
  refine ⟨hi,?_⟩
  intro k i hne
  by_cases h : Positive W i
  · by_cases ht : (2:K) = 0
    · exact active_two hs hw hg hc hf hr hm ht h hne.symm
    exact active_odd hs hw (active_spokes hs hw hg hc ha hf ht) hr hm hu ht h hne.symm
  exact .inl (hi h hne)

end Rank2.Prime
