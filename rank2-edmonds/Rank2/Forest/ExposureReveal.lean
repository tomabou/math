import Rank2.Forest.ExposureBackward

/-! The two-coordinate exposure lemma is simultaneous in the
two directions of the putative split. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}



theorem reveal : Reveal := by
  intro m K _ x r u t k l P a b C hl ha hv hx hr hu ht hk hp W he hf hg hz hu' hk' ht' hkl'
  have α : hit a C b x r ≠ 0 := (edge_iff hl ha).mp he
  have β : hit a C b k u ≠ 0 := (edge_iff hl ha).mp hf
  have γ : hit a C b t l ≠ 0 := (edge_iff hl ha).mp hg
  have δ : hit a C b t k = 0 := by
    rw [(hl.framed ha).hit C (i := t) (j := k) rfl rfl]
    exact hz
  have h : Six a C b P x r u t k l :=
    ⟨hv,fun i _ => ha i rfl,hx,hr,hu,ht,hk,hp,α,β,γ,δ⟩
  by_contra hm
  have hfr := hv.local_conditions.framed h.active
  obtain ⟨h₁,g₁⟩ := (fits_iff (u := k) (t := t) hl ha he).mp hk'
  obtain ⟨h₂,g₂⟩ := (fits_iff (u := u) (t := l) hl ha he).mp ht'
  obtain ⟨h₃,g₃⟩ := (fits_iff (u := k) (t := l) hl ha he).mp hkl'
  apply hu'
  apply (fits_iff hl ha he).mpr
  have eu := unframe_fault hfr hx hr hu ht α
  have ev := unframe_fault hfr hr hx ht hu (hit_reverse hl ha rfl rfl α)
  rw [h.forward hm eu h₁ h₂ h₃] at eu
  rw [h.backward hm ev g₁ g₂ g₃] at ev
  exact ⟨eu,ev⟩

end Rank2.Expose

