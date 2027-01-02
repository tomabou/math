import NR15.Flag.MixColor
/-! Turning a projected probe into the ordinary contact on
all selected addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b b₁ : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

open NR53.Wedge Ordered Bundle Weave Crossing
variable {s : Fin N → ℤ} {uid : Fin N → ℕ} {Z : Beam.Surface F N}
    {d : Mem (Pulse.Event F)} {X : Mem Bundle.Packet} {z w w₀ : Mem ℕ}
    {Y : Lace.Vectors F N}

def dark (s : Fin N → ℤ) (P : Reg F N) :=
  ∀ i u, P true i u → solid s 1 u

def solidAt (s : Fin N → ℤ) (X : Mem Bundle.Packet) (Y : Lace.Vectors F N) (n : ℕ) :=
  ∀ i ≤ n, ∀ j ∈ support (X i) true, solid s 1 (Y i j)

theorem dark.sample {φ : Dual F (Fin N → F)}
    (g : dark s P) (v : P c i u) : Beam.probe s c φ u = φ u := by
  cases c
  · have e : Beam.mask F s false u = u := by
      ext k
      change (if Beam.want s false k then u k else 0) = _
      exact ite_eq_left (.inl rfl)
    rw [Beam.probe,LinearMap.comp_apply,e]
  exact Beam.same (g i u v) (.inr rfl)

theorem solidAt.dark (g : solidAt s X Y n) (a : Track d true n X z w)
    (l : t ≤ n) : dark s (cabinet X Y t) := by
  rintro j _ ⟨v,rfl⟩
  obtain ⟨i,h,_⟩ := a.final_at l v
  rw [a.archived l h]
  rcases h with ⟨rfl,m⟩|⟨e,m⟩
  · exact g _ l _ m
  exact g _ (e.le.trans l) _ m.1

theorem physical_dark (v : Beam.Colored s Z) : dark s (physical s uid Z) := by
  rintro _ _ ⟨i,w,rfl,g,rfl⟩
  exact (g.resolve_left (by decide)) ▸ v i w

theorem ledger_tint {L : Type} [DecidableEq L]
    {D : Ledger F N L} {q : Bundle.Packet} {W : Fin D.n → Fin N → F}
    (h : Stores D q) (dye : ∀ i, solid s (D.tint i) (W i))
    (v : j ∈ support q true) : solid s 1 (Crossing.lookup q W j) := by
  obtain ⟨l,u⟩ := mem_pool.mp v
  let a : Fin D.n := ⟨l,u.1.trans_eq h.len⟩
  have e : name q a.val = j := u.2.2
  have c : D.tint a = 1 := by
    rw [h.color]
    change Ordered.TF.tone (Bundle.black q l) = 1
    rw [u.2.1.resolve_left (by decide)]
    rfl
  rw [← e,lookup_at h,← c]
  exact dye a

end NR15.Flag.Aux.Mix
