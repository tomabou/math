import GMP.Panels.Sheet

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

namespace Draft

variable {h}

noncomputable def payload (d : h.Draft) : UMP.Selection m :=
  match d.group,d.key with
  | .inl J,some x => h.active J.val x
  | .inr p,_ => {p.val}
  | _,_ => ∅

theorem inside {p : Fin m} (e : p ∈ d.payload) : h.group p = d.group := by
  obtain ⟨J|u,j,_|x,live,ok⟩ := d
  · cases Finset.notMem_empty p e
  · exact (h.group_peak J).mpr (h.active_sub (h.peak J) (show h.scanned J j x from ok).1 e)
  · exact (h.group_loose u).mpr (mem_singleton.mp e)
  exact (h.group_loose u).mpr (mem_singleton.mp e)

theorem height_direct (live : h.present (.inr p) j) : j = 1 :=
  Nat.le_antisymm live.2.2 live.2.1

theorem amount (hit : d.signal ≠ 0) : d.payload.card = d.step := by
  obtain ⟨J|u,j,_|x,live,ok⟩ := d
  · exact (hit rfl).elim
  · obtain ⟨mem,_,level⟩ : h.scanned J j x := ok
    change (h.active J.val x).card = j
    rw [h.active_size (h.peak J) mem,level,Nat.add_sub_cancel_left]
  · exact (card_singleton _).trans (height_direct live).symm
  exact (card_singleton _).trans (height_direct live).symm

theorem terminal (hit : d.signal ≠ 0) : d.signal = h.last d.group d.payload := by
  obtain ⟨J|u,j,_|x,live,ok⟩ := d
  · exact (hit rfl).elim
  all_goals rfl

theorem named (hit : d.signal ≠ 0) (e : d.group = .inl J) :
    ∃ x, d.key = some x ∧ h.scanned J d.step x ∧ d.payload = h.active J.val x := by
  obtain ⟨g,j,q,l,u⟩ := d
  change g = .inl J at e
  subst g
  cases q with
  | none => exact (hit rfl).elim
  | some x => exact ⟨x,rfl,u,rfl⟩

end Draft
end GMP.Panels.FrozenChart

