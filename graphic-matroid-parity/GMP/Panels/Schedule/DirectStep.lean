import GMP.Panels.Schedule.Direct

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


theorem direct_used (p : h.Loose) :
    0 < B.count (.inr p) ↔ p.val ∈ B.proposal := by
  rw [B.count_at]
  exact h.loose_used (Q := B.proposal) p

theorem next_direct (p : h.Loose) :
    (∃ i, (Y.sheet.slot i).group = .inr p) ↔
      p.val ∉ B.proposal ∧ p.val ∈ (B.next Y).proposal := by
  rw [← B.direct_used,← (B.next Y).direct_used]
  have eq := B.interval (g := .inr p) (i := 1) Y.relabel.1
  constructor
  · rintro ⟨i,g⟩
    have live := (Y.sheet.slot i).live
    rw [g] at live
    have gain := eq.mp ⟨i,g,h.size_direct live⟩
    change ¬0 < B.count (.inr p) ∧ 0 < (B.insertDay Y.relabel.1).count (.inr p)
    omega
  rintro ⟨old,new⟩
  obtain ⟨i,g,_⟩ := eq.mpr ⟨by omega,new⟩
  exact ⟨i,g⟩

noncomputable def directs := B.proposal ∩ h.loose

theorem directs_mono : B.directs ⊆ (B.next Y).directs := by
  intro u mem
  obtain ⟨inB,live⟩ := mem_inter.mp mem
  let p : h.Loose := ⟨u,live⟩
  exact mem_inter.mpr ⟨((B.next Y).direct_used p).mp
    (((B.direct_used p).mpr inB).trans_le (B.count_mono Y.relabel.1 _)),live⟩

theorem direct_gain (paired : Corridor.Paired (k+1) Z) (u : Fin m) :
    (∃ r ∈ sequenceOf Z (k+1), h.tag r = u.val) ↔
      u ∈ (B.next Y).directs ∧ u ∉ B.directs := by
  rw [Y.tagged paired]
  constructor
  · rintro ⟨p,rfl,hit⟩
    obtain ⟨old,new⟩ := (B.next_direct Y p).mp hit
    exact ⟨mem_inter.mpr ⟨new,p.property⟩,fun e => old (mem_inter.mp e).1⟩
  rintro ⟨mem,off⟩
  obtain ⟨hit,live⟩ := mem_inter.mp mem
  let p : h.Loose := ⟨u,live⟩
  exact ⟨p,rfl,(B.next_direct Y p).mpr ⟨fun old => off (mem_inter.mpr ⟨old,live⟩),hit⟩⟩

end Bag

end GMP.Panels.FrozenChart
