import Rank2.Internal.Circuits

/-! An unordered complementary pair of block labels propagates to
every exterior edge of its color, for either color. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K}
    {V F : Set (Fin m)} {i j p q x y z : Fin m} {u : Bool}
    {M : Mat2 K} {a b : K}

def Orbit (W : Cells m K) (i j x y : Fin m) :=
  (W x y = W i j ∧ W y x = W j i) ∨ (W x y = W j i ∧ W y x = W i j)

omit [Field K] in
theorem orbit_refl (W : Cells m K) (i j : Fin m) : Orbit W i j i j := .inl ⟨rfl,rfl⟩

omit [Field K] in
theorem Orbit.rev (h : Orbit W i j x y) : Orbit W i j y x :=
  h.symm.imp And.symm And.symm

omit [Field K] in
theorem Orbit.flip (h : Orbit W i j x y) : Orbit W j i x y := h.symm

omit [Field K] in
theorem Orbit.change (h : Orbit W i j x y) (he : Identical W y z x) : Orbit W i j x z := by
  rw [Orbit,← he.1,← he.2]; exact h

theorem BothColors.orbit (h : BothColors W V) (hi : i ∈ V) (hj : j ∈ V)
    (hx : x ∈ V) (hy : y ∈ V) (ha : Outer W V u i j) (hb : Outer W V u x y) :
    Orbit W i j x y := by
  let E := fun x y => Outer W V u x y ∧ Orbit W i j x y
  have hp : Propagates W V u E := by
    refine ⟨fun _ _ _ _ e => e.1,fun _ _ _ _ e => ⟨e.1.rev,e.2.rev⟩,?_⟩
    intro a ha b hb c hc e g hn
    exact ⟨g,e.2.change (e.1.identical h ha hb hc g hn)⟩
  exact (hp.all h hi hj ⟨ha,orbit_refl _ _ _⟩ hx hy hb).2

theorem Spectrum.symm (h : Spectrum M a b) : Spectrum M b a :=
  ⟨h.trace.trans (add_comm _ _),h.det.trans (mul_comm _ _)⟩

theorem Spectrum.distinct (h : Spectrum M a b) (he : a ≠ b) (hn : ¬ Pure M) :
    M ≠ M.adjugate := by
  intro he'
  have hh := h.sum
  rw [← he',← two_smul K] at hh
  have ht : (2:K) ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hh
    have hd := congrArg diag hh
    exact he (sub_eq_zero.mp (by simpa [diag] using hd.symm))
  apply hn
  have hp : Pure ((2:K) • projects M b) := by rw [hh]; exact pure_smul _
  simpa only [projects,sub_add_cancel] using (hp.cancel ht).add (pure_smul b)

def Spec (W : Cells m K) (i j p q : Fin m) :=
  Spectrum (W i j) (diag (W p q)) (diag (W q p))

structure Seeds (W : Cells m K) (i j p q : Fin m) : Prop where
  red : Color W true i j
  blue : Color W false p q
  good : Proper (W i j) (W j i)
  nice : Proper (W p q) (W q p)

namespace Seeds

theorem flip (h : Seeds W i j p q) : Seeds W j i p q :=
  ⟨h.red.rev,h.blue,h.good.reverse,h.nice⟩

theorem adj (h : Seeds W i j p q) : W j i = (W i j).adjugate := h.red.adj h.good

theorem scalar (h : Seeds W i j p q) : Pure (W p q) ∧ Pure (W q p) := h.nice.blue h.blue

theorem left (h : Seeds W i j p q) : ¬ Pure (W i j) := h.red.nonscalar h.good

theorem unequal (h : Seeds W i j p q) : diag (W p q) ≠ diag (W q p) :=
  h.blue.diff h.nice

theorem distinct (h : Seeds W i j p q) (hs : Spec W i j p q) :
    W i j ≠ W j i := by rw [h.adj]; exact Spectrum.distinct hs h.unequal h.left

theorem reverse (h : Seeds W i j p q) (hs : Spec W i j p q) :
    Spec W j i p q := by unfold Spec; rw [h.adj]; exact Spectrum.adj hs

theorem switch (h : Seeds W i j p q) {a b c d : Fin m} (ha : Orbit W i j a b)
    (hb : Orbit W p q c d) (hs : Spec W a b c d) : Spec W i j p q := by
  have hh : Spec W a b p q := by
    unfold Spec at hs
    rcases hb with hh|hh <;> rw [hh.1,hh.2] at hs
    · exact hs
    · exact hs.symm
  unfold Spec at hh
  rcases ha with ha|ha <;> rw [ha.1] at hh
  · exact hh
  · exact h.flip.reverse hh

end Seeds
end Rank2.Internal.Star
