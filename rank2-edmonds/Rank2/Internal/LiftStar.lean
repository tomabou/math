import Rank2.Internal.Solid

/-! A local failure of scalarity suffices for a short witness on
the current original surface. Its support adds only the centre. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut Transfer Pencil
open Bridge (spike spike_apply)

variable {m : ℕ} {K : Type} [Field K] {i j k : Fin m} {W : Cells m K}
    {D F G : Frames m K} {h x y ρ : Fin m → K} {p t : K} {A S C R : Mid m K}
    {a r : Left m K} {b e : Right m K} {U V : Set (Fin m)}

structure Portal (a : Left m K) (C : Mid m K) (b : Right m K) (k : Fin m)
    (h : Fin m → K) (A : Mid m K) (p : K) : Prop where
  framed : ∃ F G r e, Framed a b (Support.all m) F G ∧
    ∃ D, Spokes (cells F (closed a C b r e) G) k D h A p

theorem Center.portal (hw : Center W k) (hf : Framed a b (Support.all m) F G)
    (he : W = cells F C G) :
    Portal a C b k (weight W k) (expand (table W k)) (W k k 0 0) :=
  ⟨⟨F,G,loadRow G (f W k),loadCol F (g W k),hf,_,hw.realize hf he⟩⟩

theorem Portal.van (hw : Portal a C b k h A p) : h k = 0 := by
  obtain ⟨_,_,_,_,_,_,hs⟩ := hw.framed
  exact hs.van

theorem Portal.live (hw : Portal a C b k h A p) (hi : i ≠ k) : h i ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,hs⟩ := hw.framed
  exact hs.live _ hi

theorem Portal.update (hw : Portal a C b k h A p) (x : Fin m → K) (t : K) :
    amp (Function.update x k t) h = amp x h := by
  funext i
  by_cases e : i = k <;> simp [amp,e,hw.van]

theorem Portal.independent (hw : Portal a C b k h A p) (hm : Many K)
    (hx : regular C (scales x)) (hs : Resolves A (scales (amp x h)) S)
    (hn : ∀ t, ¬ Witness a C b (Function.update x k t)) :
    Pure (block (advance A S) k k) := by
  have hh (t : K) (ht : regular C (scales (Function.update x k t)) ∧ 1-t*p ≠ 0) :
      skew (block (advance A S) k k) (ratio t p) = 0 := by
    by_contra hu
    have hr : 1-Function.update x k t k*p ≠ 0 := by simpa using ht.2
    have hn' : skew (block (advance A S) k k) (ratio (Function.update x k t k) p) ≠ 0 := by
      simpa using hu
    rw [← hw.update _ t] at hs
    obtain ⟨_,_,_,_,hf,_,hf'⟩ := hw.framed
    exact hn t ⟨ht.1,lift_point hf hf' (of_regular ht.1) hs hr hn'⟩
  obtain ⟨u,v,w,hu,hv,hw,huv,hvw,huw⟩ := hm.three ((pole C x k hx).band (ratio_guard p))
    (by decide)
  exact pure_of_skew (hh u hu) (hh v hv) (hh w hw) (ratio_ne hu.2 hv.2 huv)
    (ratio_ne hv.2 hw.2 hvw) (ratio_ne hu.2 hw.2 huw)

def Sealed (a : Left m K) (C : Mid m K) (b : Right m K) (V : Set (Fin m)) :=
  Vanishes a C b (included V) 0

theorem Inside.supported (hx : Inside V x) : Supported (included V) x :=
  fun i hi => hx i (fun h => by rw [(mem_included _ _).mpr h] at hi; contradiction)

theorem inside_update (hx : Inside V y) (x : Fin m → K) (k : Fin m) (t : K) :
    Inside (insert k V) (Function.update (x+amp y ρ) k t - x) := by
  intro i hi
  have hn : i ≠ k := fun h => hi (Or.inl h)
  have hs : i ∉ V := fun h => hi (Or.inr h)
  simp [amp,Function.update_of_ne hn,hx _ hs]

theorem Sealed.restrict (hz : Sealed (moveL C R a) (advance C R) (moveR C R b) V)
    (hr : Resolves C (scales x) R) (ho : a*R*b = 0)
    (hy : Inside V (y-x)) : ¬ Witness a C b y := by
  rintro ⟨hreg,hne⟩
  apply hne
  have he : scales x + scales (y-x) = scales y := by rw [← scales_add,add_sub_cancel]
  have ht := of_regular hreg
  rw [← he] at ht
  have hm := of_regular (after_regular hr ht.regular)
  rw [← he,transfer_move hr ht hm,ho,zero_add]
  exact hz.atPoint _ hy.supported hm

theorem Portal.cancel (hw : Portal a C b k h A p) (hy : Inside V y) (hk : k ∉ V) :
    amp (amp y h⁻¹) h = y := by
  funext i
  by_cases hi : i = k
  · subst i; simp [amp,hy _ hk]
  · simp [amp,mul_inv_cancel_left₀ (hw.live hi)]

theorem Portal.solid (hw : Portal a C b k h A p) (hm : Many K)
    (hr : Resolves C (scales x) R) (hs : Resolves A (scales (amp x h)) S)
    (ho : a*R*b = 0) (hk : k ∉ V)
    (hz : Sealed (moveL C R a) (advance C R) (moveR C R b) (insert k V)) :
    Solid (advance A S) (advance C R) h⁻¹ k V := by
  intro y hy hy' Q hq
  have hreg := (hr.compose (of_regular hy')).regular
  rw [← scales_add] at hreg
  have hh := hs.compose hq
  rw [← scales_add,← hw.cancel hy hk,← amp_add] at hh
  rw [advance_compose]
  exact hw.independent hm hreg hh (fun t => hz.restrict hr ho (inside_update hy x k t))

end Rank2.Internal.Star
