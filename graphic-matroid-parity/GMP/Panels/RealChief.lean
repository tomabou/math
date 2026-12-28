import GMP.Panels.RealTrial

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

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

theorem chief_active (permission : P.Permission) (live : P.on r)
    (high : 3 ≤ (h.word r).kind) :
    h.chief r ∈ P.peers r ∧ h.keyAt (h.chief r) = none := by
  obtain ⟨J,j,⟨q,k,eq,t⟩⟩ := h.shell_at high
  have read := (congrArg h.unpack eq).symm.trans (h.loc_read t k)
  have on : P.available J j (second r) q := Eq.mpr (congrArg P.on eq) live
  have zero : P.available J j (second r) none := by
    cases q with
    | none => exact on
    | some x => exact permission.zero _ _ _ t x k on
  rw [h.chief_of read]
  exact ⟨P.peers_add live read (h.copy_none _ _) zero,h.key_loc t (h.copy_none _ _)⟩

theorem row_equivalent (permission : P.Permission) (live : P.on r)
    (high : 3 ≤ (h.word r).kind) (key : h.keyAt r = some x) (sealed : t.Sealed x)
    (row : Bool) (i : h.Badge) :
    P.trial row r i = P.trial row (h.chief r) i := by
  obtain ⟨J,j,⟨q,k,eq,t⟩⟩ := h.shell_at high
  have read := (congrArg h.unpack eq).symm.trans (h.loc_read t k)
  have ink : q = some x := (h.key_read read).symm.trans key
  subst q
  have on := ((P.peers_mem live).mp (P.chief_active permission live high).1).2
  rw [h.chief_of read] at on ⊢
  rw [P.trial_at read,P.trial_slot live read (h.copy_none _ _) on]
  let f := if row then h.upperPort i else h.lowerPort i
  obtain ⟨l,lin,off⟩ := P.good.line f (.inl J) j
  have vanish : P.A f (h.outlet (.inl J) j (atom x)) = P.A f (h.outlet (.inl J) j 0) := by
    rw [lin (atom x),off _ sealed,add_zero]
  exact if_congr Iff.rfl vanish rfl

end Scene

end GMP.Panels.FrozenChart
