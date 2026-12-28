import GMP.Local.Transpose

/-!
# A single pair of coordinates for a whole effect

Every contributing non-tip coordinate has the same level and
the same membership pattern in all positive descendant cuts.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem in_cluster (hi : h.family.keep k i) (orig : x ∈ h.original Q) (mx : x ∈ h.members i) :
    x ∈ h.cluster i Q := by
  obtain ⟨p,mp,b,rfl⟩ := h.original_iff.mp orig
  exact h.original_real.mpr (mem_inter.mpr ⟨mp,(h.endpoint hi.1 p b).mpr mx⟩)

variable {R : Focus n m}

structure TwoKeys (i : ℕ) (Q : UMP.Selection m) (f : ℕ) (y : Node n m)
    (R : Focus n m) (L : SignalSpace n m) : Prop where
  keep : h.family.keep k i
  high : h.target i Q < f
  read : h.Readable i Q y
  last : ∃ j, h.family.keep k j ∧ h.members j ⊆ h.members i ∧ h.Factor j Q f R ∧
    ∀ z, L z ≠ 0 → h.level z = f ∧ h.Ending i Q z j

namespace TwoKeys

variable {h} {L : SignalSpace n m} (p : h.TwoKeys i Q f y R L)
include p

theorem within (C : SignalSpace n m) : h.Within i Q (h.brief i Q y R C) := by
  intro x nz
  obtain ⟨_,_,sub,factor,_⟩ := p.last
  rcases h.brief_support nz with rfl|⟨E,rfl⟩
  · exact h.in_cluster p.keep (h.read_input p.read).1 (h.read_input p.read).2
  exact h.in_cluster p.keep (h.factor_input factor).1 (sub (h.factor_input factor).2)

theorem two (C : SignalSpace n m) :
    (univ.filter (fun x => h.brief i Q y R C x ≠ 0)).card ≤ 2 := by
  let F := insert y (R.toFinset.image Prod.fst)
  have sub : (univ.filter fun x => h.brief i Q y R C x ≠ 0) ⊆ F := by
    intro x m
    rcases h.brief_support (mem_filter.mp m).2 with e|⟨E,rfl⟩
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨(x,E),by simp,rfl⟩))
  refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
  rcases R with _|⟨x,E⟩ <;> simp

theorem equation (run : Change.Lineage G.matrix s t h.code)
    (lit : h.Illuminated Q) (v : h.Legal i Q f C) :
    h.brief i Q y R (h.coefficients L) ⬝ᵥ h.majorPart C =
      h.coefficients L ⬝ᵥ h.K0 *ᵥ h.majorPart C := by
  rw [h.brief_dot]
  obtain ⟨j,_,_,factor,all⟩ := p.last
  have eval (A : SignalSpace n m) :
      h.coefficients L ⬝ᵥ (h.K0 *ᵥ A) = ∑ z, L z * h.gauge z A := by
    simp only [dotProduct,coefficients,sum_mul,mul_assoc,gauge,mul_sum]
    rw [sum_comm]
  rw [eval,eval]
  apply sum_congr rfl
  intro z _
  by_cases nz : L z = 0
  · rw [nz,zero_mul,zero_mul]
  obtain ⟨rfl,path⟩ := all z nz
  rw [← h.short_gauge run lit p.keep path p.high p.read factor v]

end TwoKeys

end GMP.Panels.FrozenChart
