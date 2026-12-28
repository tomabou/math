import GMP.Panels.KeyTone
import GMP.Panels.KeyPrivate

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


theorem outlet_tone (issued : h.present g j) (new : B.count g < j)
    (exit : h.copy g j q) (b : Bool) (i : ↥B.U) :
    h.tone (h.outlet g j (h.encoding g q b)) i.val =
      B.vector (h.outlet g j (h.encoding g q b)) i := by
  have area : ∀ x, h.ordinarySignal (h.outlet g j (h.encoding g q b)) x ≠ 0 →
      h.zoneOf g x := by
    intro x nz
    obtain ⟨c,e,_,read⟩ := h.signal_now nz
    cases e
    exact h.encoding_scope (b := b) exit read
  rcases g with J|p
  · let z := h.outlet (.inl J) j (h.encoding (.inl J) q b)
    have eq : B.offset z i.val =
        if i.val ∈ B.localPositions J then ∑ v, h.stencil z v * h.K0 v i.val else 0 := by
      have step : j-1+1=j := Nat.sub_add_cancel issued.2.1
      simp only [z,outlet,offset,step]
    change h.tone z i.val = B.vector z i
    rw [vector,eq]
    split
    · next m =>
      have same := (B.local_iff i.property J).mp m
      rw [show ∀ a : Bit, a+a=0 by decide]
      apply sum_eq_zero
      intro x _
      by_cases nz : h.ordinarySignal z x = 0
      · exact mul_eq_zero_of_left nz _
      have b := ((h.mem_top (h.peak J)).mp (area x nz)).1.trans same.symm
      rw [ite_eq_right (not_ne_iff.mpr b),mul_zero]
    · next off =>
      rw [add_zero]
      apply tone_full
      exact fun x nz _ eq => off ((B.local_iff i.property J).mpr
        (eq.symm.trans ((h.mem_top (h.peak J)).mp (area x nz)).1))
  rw [vector]
  change _ = _ + (0 : Bit)
  rw [add_zero]
  apply tone_full
  intro x nz hit
  obtain rfl : x = .inl (p.val,true) := area x nz
  exact B.direct_apart p (B.no_direct issued new) i.property true (spoke_side hit)

theorem vector_of (valid : B.Unused c₁) (i : ↥B.U) :
    h.tone c₁ i.val + B.recall c₁ i.val = B.vector c₁ i := by
  cases valid with
  | source z free =>
    rw [vector]
    apply congrArg (· + (0 : Bit))
    apply tone_full
    intro x nz hit
    obtain ⟨c,e,_,read⟩ := h.signal_now nz
    cases e
    change atom (unitRow m (2*m+n) z) x ≠ 0 at read
    obtain rfl : unitRow m (2*m+n) z = x := by simpa [atom] using read
    exact B.free_apart z free i.property (spoke_side hit)
  | enter g j issued new =>
    rw [B.inlet_full issued new,vector]
    cases g <;> rfl
  | leave d b new =>
    rw [B.outlet_tone d.live new d.exit]
    exact add_zero _


end Bag
end GMP.Panels.FrozenChart

