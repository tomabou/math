import GMP.Panels.FutureDisplay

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

namespace Forecast

variable {h} {B : h.Bag} (f : B.Forecast D Q)


theorem genuine (ok : h.present g j) (bound : j ≤ h.lengths Q g) :
    h.genuine g (addition h Q g j) := by
  cases g with
  | inl J => trivial
  | inr p =>
    rw [genuine,addition]
    simp only [h.loose_length]
    obtain ⟨_,pos,le⟩ := ok
    rw [limit] at le
    have : j = (if p.val ∈ Q then 1 else 0) := by
      rw [h.loose_length] at bound
      by_cases a : p.val ∈ Q <;> simp only [a,↓reduceIte] at bound ⊢ <;> omega
    simp only [← this,↓reduceIte]
    rfl

include f

theorem visible {ε : Bool} (high : B.count g < j)
    (nz : h.blend g (addition h Q g j) q ≠ 0) :
    h.copy g j q ∧ (g ∉ B.closed ε → B.live ε g j q) := by
  rcases g with J|p
  · cases q with
    | none => exact ⟨trivial,fun a => B.at_zero.mpr ⟨high,mt B.peak_closed.mpr a⟩⟩
    | some x =>
      rw [blend,addition] at nz
      obtain ⟨z,old,near⟩ := h.named_new nz
      split at old
      · next e =>
          rw [last,h.projected_part] at old
          have up : h.target J.val Q = h.base J.val + j := by rw [target,e,h.peak_length]
          have read := near.scanned (h.support_readable J up old)
          have name := h.named_mass old
          have pass := B.permits_extension (J := J)
            (Subset.trans inter_subset_left f.keep) (h.open_visible name.1 name.2)
          exact ⟨read,fun a => B.at_exit.mpr ⟨high,mt B.peak_closed.mpr a,
            fun used => near.allowed (pass used)⟩⟩
      exact ((h.named_mass old).1 rfl).elim
  refine ⟨?_,fun _ => B.at_direct.mpr high⟩
  cases q with
  | none => trivial
  | some x => simp [blend] at nz

end Forecast
end GMP.Panels.FrozenChart
