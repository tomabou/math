import GMP.Panels.Rim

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

variable {v w : B.Rim}


theorem endpoint_now (v : B.Rim) : ∃ p, B.endpoint v = some p ∧ h.future p = false := by
  rcases v with _|_|_ <;> exact ⟨_,rfl,rfl⟩

theorem endpoint_allowed (v : B.Rim) (x : Node n m) (nz : B.portRow v x ≠ 0) :
    ∃ p, B.endpoint v = some p ∧ h.ports.allowed (h.projectPlug p) x := by
  rcases v with u|⟨g,l⟩|z
  · obtain rfl : h.first u.val = x := by simpa [portRow,row,atom] using nz
    exact ⟨_,rfl,h.first_allowed _⟩
  · exact ⟨_,rfl,h.last_allowed l nz (h.last g B.proposal)⟩
  obtain rfl : unitRow _ _ z.val = x := by simpa [portRow,row,atom] using nz
  exact ⟨_,rfl,h.source_level (B.sub z.property),rfl⟩

theorem endpoint_signal (v : B.Rim) : h.ordinarySignal (B.endpoint v) = B.portRow v := by
  funext x
  obtain ⟨p,e,now⟩ := B.endpoint_now v
  have arg : Layout.argument h.ports.bud h.ports.src (h.projectPlug p) = B.portRow v := by
    rcases v with _|_|_ <;> cases e <;> rfl
  rw [e,ordinarySignal,now,ite_eq_right (by decide),Layout.Ports.vector,arg]
  split
  · rfl
  next off =>
    symm
    by_contra nz
    obtain ⟨q,qeq,ok⟩ := B.endpoint_allowed v x nz
    obtain rfl := Option.some.inj (e.symm.trans qeq)
    exact off ok

theorem row_level (nz : B.portRow v x ≠ 0) : h.level x = B.gauge v := by
  rw [← B.endpoint_signal] at nz
  exact (h.ordinary_data nz).1

theorem index_one (v : B.Rim) : B.portRow v (B.indexAt v) = 1 := by
  rcases v with u|⟨J|p,l⟩|z
  · simp [portRow,row,indexAt,atom]
  · exact B.anchor_visible (B.positive l)
  · simp [portRow,row,last,indexAt,atom]
  · simp [portRow,row,indexAt,atom]

theorem index_age (v : B.Rim) : h.level (B.indexAt v) = B.gauge v :=
  B.row_level (v := v) (x := B.indexAt v) (by rw [B.index_one]; exact one_ne_zero)


end Bag
end GMP.Panels.FrozenChart
