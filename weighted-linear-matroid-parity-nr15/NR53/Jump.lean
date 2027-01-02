import NR53.ReadPrice

/-! P.11.3. The simultaneous-opening theorem allows an integer
right endpoint. If the minimum increased by less than the elapsed
time, all minimizing directions are old active directions. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge

structure Jump (P : ℤ → Prop) (t : ℕ) (r w : ℤ) : Prop where
  mono : r ≤ w
  lower : ∀ v, P v → w ≤ v
  or_best : r + t ≤ w ∨ P w

namespace EndTime
variable [Fintype G] (h : EndTime g S B c p u t) {d : I → ℕ} (e : g.Safe B c p u d t)
  {s : I → ℤ} {P : G → FamilyOut F I} {A : G → Set (Ext F (I → F))}
  {z : I → F} {r w : ℤ}
include h e

theorem jump (a : Release S g.sign A)
    (f : ∀ k, Realizes (g.advance p t) s (P k) (A k))
    (b : Bid p u z r) (q : Bid (g.advance p t) (u-t) (g.pullRow z) w) :
    Jump (Costs (Join P Set.univ) (matrixForm (g.outside_alt h.scene.alt))
      (g.pullRow c) (g.pullRow z)) t r w := by
  have y := h.scene.preserve_bid g b
  have v := h.receipt e a f
  have m (i) (l : g.pullRow z i ≠ 0) :
      r + t + (t:ℤ)*g.velocity i ≤ g.advance p t i - (u - t) := by
    have := y.1 _ l
    unfold Guide.advance
    omega
  refine ⟨?_,v.lower q,?_⟩
  · obtain ⟨i,x,n⟩ := q.2
    have l := m i x
    rcases g.possible i with c|c|c <;> rw [c] at l <;> omega
  · by_cases l : r + t ≤ w
    · exact Or.inl l
    right
    apply (v.exact q ?_).1
    intro i x n
    have j := m i x
    rw [← g.falls]
    rcases g.possible i with c|c|c <;> rw [c] at j <;> omega

end EndTime

namespace Jump
variable {P : ℤ → Prop} {r w z : ℤ} {a b : ℕ}

theorem add (h : Jump P a r w) (m : Jump P b w z) : Jump P (a+b) r z := by
  refine ⟨h.mono.trans m.mono,m.lower,?_⟩
  rcases h.or_best with v|v
  · rcases m.or_best with u|u
    · left; omega
    · exact Or.inr u
  · exact Or.inr ((le_antisymm m.mono (m.lower _ v)) ▸ v)

theorem finish {M L : ℕ} (h : Jump P a r w)
    (n : -(M:ℤ) ≤ r) (d : M+L+2 ≤ a) (c : ∀ v, P v → v ≤ L) :
    (w ≤ L ↔ ∃ v, P v) ∧ (w ≤ L → BestPrice P w) ∧ (L < w → ∀ v, ¬ P v) := by
  have t (e : w ≤ L) : P w := h.or_best.resolve_left (by omega)
  refine ⟨⟨fun e => ⟨_,t e⟩,?_⟩,fun e => ⟨t e,h.lower⟩,?_⟩
  · rintro ⟨v,e⟩
    exact (h.lower _ e).trans (c _ e)
  · intro e v q
    exact (not_le.mpr e) ((h.lower _ q).trans (c _ q))

end Jump
end NR53.Skew.Hubs
