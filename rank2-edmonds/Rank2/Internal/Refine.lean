import Rank2.Internal.Boundary

/-! A failing boundary comparison splits a part strictly and never
separates the vertices of a true cut contained in that part. Only
two external vertices are used during this refinement. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A} {p : Priority G}
    {P S U : Set V} {i z w v x y : V}

def Exposed (G : Web V A) (z w v : V) := G.edge v z ∨ G.edge v w

structure Colors (p : Priority G) (i z w : V) (P S : Set V) : Prop where
  sub : S ⊆ P
  rule : ∀ v ∈ P, v ∈ S ↔ G.Fits i z v w ∧ (Exposed G z w v ∨ p.parent v ∈ S)

structure Separates (G : Web V A) (P S : Set V) : Prop where
  sub : S ⊆ P
  left : S.Nonempty
  right : (P \ S).Nonempty
  respect : ∀ U ⊆ P, G.Split U → U ⊆ S ∨ U ⊆ P \ S

namespace Colors

theorem propagation (hs : G.Split U) (hx : x ∈ U) (hy : y ∉ U)
    (he : G.edge x y) (hz : z ∉ U) (hw : w ∉ U)
    (h : G.Fits i z x w) (hv : v ∈ U) : G.Fits i z v w :=
  (hs x hx y hy he v hv w hw).prop (hs x hx y hy he v hv z hz) h

theorem exposures (hs : G.Split U) (hx : x ∈ U) (hy : y ∉ U)
    (he : G.edge x y) (hz : z ∉ U) (hw : w ∉ U)
    (hv : v ∈ U) (hvy : G.edge v y) : Exposed G z w v ↔ Exposed G z w x := by
  have hh (u : V) (hu : u ∉ U) : G.edge v u ↔ G.edge x u :=
    ((hs x hx y hy he v hv u hu).edges he).trans (and_iff_right hvy)
  exact or_congr (hh z hz) (hh w hw)

theorem agree (hc : Colors p i z w P S) (hp : p.Base i z P) (hw : w ∉ P)
    (hu : U ⊆ P) (hs : G.Split U) (hx : p.Base x y U) :
    ∀ v ∈ U, v ∈ S ↔ x ∈ S := by
  have hz' : z ∉ U := fun h => hp.outside (hu h)
  have hw' : w ∉ U := fun h => hw (hu h)
  refine hx.induction hs ?_ ?_
  · intro v hv he
    have h₁ : G.Fits i z v w ↔ G.Fits i z x w :=
      ⟨fun h => propagation hs hv hx.outside he hz' hw' h hx.mem,
       fun h => propagation hs hx.mem hx.outside hx.edge hz' hw' h hv⟩
    rw [hc.rule v (hu hv),hc.rule x (hu hx.mem),hx.common hs hv he,hx.exit,h₁,
      exposures hs hx.mem hx.outside hx.edge hz' hw' hv he]
  · intro v hv he ih
    have hn : ¬Exposed G z w v := by
      rintro (hz|hw)
      · exact he (hx.border hs hv hz' hz).1
      · exact he (hx.border hs hv hw' hw).1
    rw [hc.rule v (hu hv),or_iff_right hn,ih,and_iff_right_iff_imp]
    intro h
    exact propagation hs hx.mem hx.outside hx.edge hz' hw'
      ((hc.rule _ (hu hx.mem)).mp h).1 hv

theorem respects (hc : Colors p i z w P S) (hp : p.Base i z P) (hw : w ∉ P)
    (hu : U ⊆ P) (hs : G.Split U) : U ⊆ S ∨ U ⊆ P \ S := by
  by_cases h : U.Nonempty
  · obtain ⟨x,y,hx⟩ := p.exists_base (fun h => hp.avoids (hu h)) h
    have he := hc.agree hp hw hu hs hx
    by_cases h₁ : x ∈ S
    · exact Or.inl (fun v hv => (he v hv).mpr h₁)
    · exact Or.inr (fun v hv => ⟨hu hv,(he v hv).not.mpr h₁⟩)
  · exact Or.inl (fun v hv => False.elim (h ⟨v,hv⟩))

theorem divides (hc : Colors p i z w P S) (hp : p.Base i z P) (hw : w ∉ P)
    (hf : ∃ v ∈ P, ¬G.Fits i z v w) : Separates G P S := by
  obtain ⟨v,hv,hn⟩ := hf
  exact ⟨hc.sub,⟨i,(hc.rule i hp.mem).mpr ⟨Web.fits_row hp.edge w,.inl (.inl hp.edge)⟩⟩,
    ⟨v,hv,fun h => hn ((hc.rule v hv).mp h).1⟩,fun _ hu hs => hc.respects hp hw hu hs⟩

end Colors

end Rank2.Internal.Cut

