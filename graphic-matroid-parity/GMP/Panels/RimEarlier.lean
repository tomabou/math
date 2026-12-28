import GMP.Panels.RimRepresent
import GMP.Panels.SheetDual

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

open scoped Classical
open Sum GMP.Search.Names GMP.Shell.Meta

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)

variable {v w : B.Rim}


theorem private_miss (unused : B.Unused c₁) (gt : 1 < j) (le : j ≤ B.count g) :
    h.plate (h.inlet g j) c₁ = 0 := by
  by_contra nz
  obtain ⟨E,eq⟩ := h.input_link gt nz
  cases unused with
  | source => cases eq
  | enter => cases eq
  | leave d _ new =>
    simp only [outlet,Option.some.injEq,inr.injEq,inl.injEq,Prod.mk.injEq] at eq
    obtain ⟨e,t,_⟩ := eq
    rw [e] at new
    omega

theorem private_quiet (gt : 1 < j) (le : j ≤ B.count g) (v : B.Rim) :
    h.plate (h.inlet g j) (B.endpoint v) = 0 := by
  by_contra nz
  obtain ⟨_,a,_⟩ := B.next_hit gt nz
  omega

theorem earlier_zero (unused : B.Unused c₁) (i : B.Slot)
    (early : (B.log.slot i).step < B.count (B.log.slot i).group) :
    B.log.dual c₁ (.inr (.inl i)) = 0 := by
  obtain ⟨j,same,step⟩ := B.reg.exists_slot (Nat.succ_pos _) early
  have pos := (B.log.slot i).live.2.1
  have gt : 1 < (B.log.slot j).step := by omega
  have le := B.log.height_at j
  apply B.reg.vanish (j := .inl j)
  · rw [h.swap_contact]
    exact B.private_miss unused gt le
  · rw [h.swap_contact]
    have unit := h.input_one (B.log.slot j).live gt (B.log.slot i).signal
    rw [show (B.log.slot j).step - 1 = (B.log.slot i).step by omega,same] at unit
    rw [Sheet.frame,Sheet.frame,Draft.input,same]
    exact unit
  intro e nz
  rw [h.swap_contact] at nz
  rcases e with x|x|x
  · obtain ⟨_,p⟩ := h.input_link gt nz
    cases p
  · obtain ⟨eq,next⟩ := h.link_out gt nz
    obtain rfl := B.reg.occupied (eq.trans same) (by omega)
    rfl
  obtain ⟨_,p⟩ := h.input_link gt nz
  cases p


end Bag
end GMP.Panels.FrozenChart
