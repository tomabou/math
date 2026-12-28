import GMP.Panels.Schedule.Issued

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

attribute [local irreducible] charts pack

namespace Bag

variable {h} (B : h.Bag)

variable {ε : Bool} {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

open Scene.Day

open Commit

variable {L : Ledger} {bits : Array Bool}


def filed (_Y : (B.view ε).Day Z) (bits : Array Bool) (L : Ledger) : Ledger :=
  logs (h.book bits) (ε,k+1) L (sequenceOf Z (k+1))

theorem listed_interval (paired : Corridor.Paired (k+1) Z) (bits : Array Bool)
    (J : h.Peak) (step : ℕ) :
    (∃ r ∈ sequenceOf Z (k+1), Journal.Writes (h.book bits) (h.topID J) r ∧
      ((h.book bits).info r.val).step = step) ↔
      B.count (.inl J) < step ∧ step ≤ (B.next Y).count (.inl J) := by
  rw [next,← B.interval Y.relabel.1]
  constructor
  · rintro ⟨r,mem,hit,level⟩
    obtain ⟨i,_,g,eq⟩ := Y.issued_at paired mem hit
    exact ⟨i,g,eq.symm.trans level⟩
  rintro ⟨i,g,eq⟩
  have ok := Y.issue (bits := bits) i g
  exact ⟨_,selected i,ok.1,ok.2.trans eq⟩

theorem filed_count (paired : Corridor.Paired (k+1) Z) (v : B.LedgerOK ε L)
    (bits : Array Bool) (J : h.Peak) :
    (terminal (B.filed Y bits L) (h.topID J)).1 = (B.next Y).count (.inl J) := by
  have g := v.clear (bits := bits) (xs := sequenceOf Z (k+1))
  have old := v.count J
  have gain : B.count (.inl J) ≤ (B.next Y).count (.inl J) := B.count_mono Y.relabel.1 _
  have rows := B.listed_interval Y paired bits J
  unfold filed
  apply Nat.le_antisymm
  · rcases g.origin (ε,k+1) (h.topID J) with ⟨eq,_⟩|⟨r,mem,hit,eq,_⟩
    · exact eq.symm.trans_le (old.trans_le gain)
    exact ((rows _).mp ⟨r,mem,hit,eq⟩).2
  obtain ⟨le,upper⟩ := g.maximum (ε,k+1) (h.topID J)
  rcases gain.eq_or_lt with eq|lt
  · exact (old.trans eq).symm.trans_le le
  obtain ⟨r,mem,hit,eq⟩ := (rows _).mpr ⟨lt,le_rfl⟩
  exact eq.symm.trans_le (upper _ mem hit)

end Bag

end GMP.Panels.FrozenChart

