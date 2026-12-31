import Rank2.Internal.Paint

/-! The four-site obstruction, including simultaneous regularity in
both charts and validity in arbitrary characteristic. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K}
    {A C : Mid m K} {i j p q k : Fin m} {t : K}
    {V : Set (Fin m)} {ρ : Fin m → K}

theorem Path4.spectral (h : Path4 W i j p q)
    (hi : i ∈ V) (hj : j ∈ V) (hp : p ∈ V) (hq : q ∈ V)
    (hw : Paint W V) (hz : Jump W Z p t V) (hg : Paint Z V) :
    Spectrum (W i j) (diag (W i q)) (diag (W q i)) := by
  have h₁ := hw.forced hi hp hj h.ip h.ij h.pj
  have h₂ := hw.forced hj hq hp h.jq h.pj.rev h.pq.rev
  have h₃ := hw.forced hp hq hi h.pq h.ip.rev h.iq.rev
  have h₄ := hw.forced hi hj hq h.ij h.iq h.jq
  have h₅ := h.jump hz hi hj hp hq
  have h₆ := hg.forced hi hj hq h₅.ij h₅.iq h₅.jq
  have hd : W p j = W i j := h₁.1.symm
  have hf : W p q = W i j := h₂.2.symm.trans hd
  have hd' : W j p = (W i j).adjugate :=
    (h.pj.adj (hw.proper _ hp _ hj)).trans (congrArg Matrix.adjugate hd)
  have hf' : W q p = (W i j).adjugate :=
    (h.pq.adj (hw.proper _ hp _ hq)).trans (congrArg Matrix.adjugate hf)
  have hu := hz.out_unit _ hq
  have hv := hz.in_unit _ hq
  rw [hf] at hu
  rw [hf'] at hv
  obtain ⟨hc,he⟩ := (hw.proper _ hi _ hq).blue h.iq
  obtain ⟨hl,hr⟩ := (hg.proper _ hi _ hq).blue h₅.iq
  have ha := hz.step _ hi _ hq
  have hb := hz.step _ hj _ hq
  have ha' := hz.step _ hq _ hi
  have hb' := hz.step _ hq _ hj
  rw [Step,hf,h₃.2,hc.eq] at ha
  rw [Step,hf,hd',← h₄.1,← h₆.1,hc.eq] at hb
  rw [Step,hf',h₃.1,he.eq] at ha'
  rw [Step,hf',hd,← h₄.2,← h₆.2,he.eq] at hb'
  exact roots (linked_root hl hz.pos hu ha hb) (linked_root_rev hr hz.pos hv ha' hb')
    (h.iq.diff (hw.proper _ hi _ hq))

theorem Solid.path (hm : Rich K) (h : Solid A C ρ k V)
    (hi : i ∈ V) (hj : j ∈ V) (hp : p ∈ V) (hq : q ∈ V)
    (li : Live A k i) (lj : Live A k j) (lp : Live A k p) (lq : Live A k q)
    (he : Path4 (face A k) i j p q) :
    Spectrum (face A k i j) (diag (face A k i q)) (diag (face A k q i)) := by
  let f : Fin 4 → Fin m := ![i,j,p,q]
  have hf : Set.range f ⊆ V := fun {a} => quad (P := (· ∈ V)) hi hj hp hq a
  have hg : ∀ i ∈ Set.range f, Live A k i := quad li lj lp lq
  have h₁ : i ∈ Set.range f := ⟨0,rfl⟩
  have h₂ : j ∈ Set.range f := ⟨1,rfl⟩
  have h₃ : p ∈ Set.range f := ⟨2,rfl⟩
  have h₄ : q ∈ Set.range f := ⟨3,rfl⟩
  obtain ⟨_,_,_,he',hl,hz⟩ := (h.mono hf).jump hm h₃ lp Set.Subset.rfl hg
  exact he.spectral h₁ h₂ h₃ h₄ ((h.mono hf).paint hm hg) hz (he'.paint hm hl)

end Rank2.Internal.Star
