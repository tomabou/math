import GMP.Panels.KeyApart
import GMP.Panels.KeyContact
import GMP.Panels.VectorReal

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)


theorem spoke_side (nz : h.spoke x y ≠ 0) :
    (config G.matrix s).base x ≠ (config G.matrix s).base y := by
  obtain ⟨i,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact fun e => h.K0_side (right_ne_zero_of_mul hit)
    ((h.physical.side _ _ (glyph_uses (left_ne_zero_of_mul hit))).trans e)

theorem tone_full (z : h.Terminal) (i : Node n m)
    (sep : ∀ x, h.ordinarySignal z x ≠ 0 → h.spoke x i ≠ 0 → t.block x ≠ t.block i) :
    h.tone z i = ∑ j, h.stencil z j * h.K0 j i := by
  rw [tone,h.spoke_apply]
  apply sum_congr rfl
  intro x _
  by_cases a : h.ordinarySignal z x = 0
  · simp [a]
  by_cases b : h.spoke x i = 0
  · simp [b]
  rw [ite_eq_left (sep x a b)]

theorem no_direct (ready : h.present (.inr p) j) (new : B.count (.inr p) < j) :
    p.val ∉ B.proposal := by
  intro mp
  have pos : 0 < B.count (.inr p) := by
    rw [B.count_at]
    exact (h.loose_used p).mpr mp
  have bound : j ≤ 1 := ready.2.2
  omega

theorem inlet_full (issued : h.present g j) (new : B.count g < j) (i : ↥B.U) :
    h.tone (h.inlet g j) i.val = ∑ v, h.stencil (h.inlet g j) v * h.K0 v i.val := by
  apply tone_full
  intro x nz hit
  obtain ⟨c,e,early,read⟩ := h.signal_now nz
  cases e
  change atom (h.first g) x ≠ 0 at read
  obtain rfl : h.first g = x := by simpa [atom] using read
  rcases g with J|p
  · have low : j - 1 = 0 := by simpa [future,UMP.Shell.Chain.later] using early
    have start : B.count (.inl J) = 0 := by omega
    intro eq
    change t.block (h.bud J.val) = t.block i.val at eq
    rw [(h.isBlock (h.peak J)).1] at eq
    have localI := (B.local_iff i.property J).mpr eq.symm
    obtain ⟨q,m,_,_⟩ := h.original_iff.mp localI
    rw [B.count_at,h.peak_part] at start
    exact (card_pos.mpr ⟨q,m⟩).ne start.symm
  exact B.direct_apart p (B.no_direct issued new) i.property false (spoke_side hit)


end Bag
end GMP.Panels.FrozenChart

