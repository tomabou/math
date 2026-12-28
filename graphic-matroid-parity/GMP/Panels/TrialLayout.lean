import GMP.Panels.TrialFaces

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

open UMP.Shell.Chain Subdivision

namespace Sheet

variable {h} {I R : Type} (p : h.Sheet I R) {B : h.Bag} {ε : Bool}

theorem upperPort (i : V I R) (hi : k+1 ≤ p.labels i) :
    h.upperPort (h.token (p.placeOf i)) = p.trial i ∧ h.rank (p.placeOf i) + p.labels i = 2*k+2 := by
  rcases i with a|(a|r)
  · exact (p.slot a).entry_upper hi
  · exact (p.slot a).exit_upper hi
  exact False.elim ((Nat.not_succ_le_zero k) hi)

theorem lowerPort (i : V I R) (lo : p.labels i ≤ k) :
    h.lowerPort (h.token (p.placeOf i)) = p.trial i ∧ h.rank (p.placeOf i) = p.labels i := by
  rcases i with a|(a|r)
  · exact (p.slot a).entry_lower lo
  · exact (p.slot a).exit_lower lo
  refine ⟨?_,h.rank_of (h.first_read _)⟩
  change h.lowerFace (h.position (inl (p.origin r)) false) false = _
  rw [lowerFace,h.first_read]
  rfl

theorem folded (i : V I R) (lo : p.labels i ≤ k) :
    p.placeOf (Subdivision.mate i) = p.placeOf i := by
  rcases i with a|(a|r)
  · apply (p.slot a).same
    exact fun e => (Nat.not_succ_le_self k) ((((p.slot a).meeting).mp e).symm.trans_le lo)
  · apply Eq.symm
    exact (p.slot a).same (fun e => (Nat.not_succ_le_self k) (e.symm.trans_le lo))
  rfl

def Enabled (B : h.Bag) (ε : Bool) :=
  (∀ i, B.usable ε (p.slot i)) ∧ (∀ r, (p.origin r).val ∈ B.free)

theorem enabled (on : p.Enabled B ε) (i : V I R) : B.sense ε (p.placeOf i) := by
  rcases i with a|(a|r)
  · exact (B.at_draft (p.slot a).left_read).mpr (on.1 a)
  · exact (B.at_draft (p.slot a).right_read).mpr (on.1 a)
  exact (B.at_root (h.first_read _)).mpr (on.2 r)

theorem lift (on : p.Enabled B ε) :
    Lift (B.table.submatrix p.trial p.trial) p.labels k (B.view ε).virtual p.placeOf := by
  refine ⟨fun x e => ?_,fun i e => .inl (p.top i e),fun x _ le => p.folded x le,fun x y l eq => ?_⟩
  · have level := (p.lowerPort x (by omega)).2.trans e
    exact ⟨level,((B.view ε).source_iff _).mpr ⟨p.enabled on x,level⟩⟩
  obtain ⟨t,u⟩ := p.upperPort x (by omega)
  obtain ⟨a,c⟩ := p.lowerPort y l
  have lev : h.rank (p.placeOf x) = h.rank (p.placeOf y)+1 := by omega
  have hit := (B.view ε).adjacent (e := h.token (p.placeOf x)) (f := h.token (p.placeOf y))
    ⟨p.enabled on x,lev⟩ ⟨p.enabled on y,rfl⟩
  rw [t,a] at hit
  exact hit

end Sheet
end GMP.Panels.FrozenChart

