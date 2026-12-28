import GMP.Panels.KeyZone
import GMP.Panels.DeletionQuartet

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


theorem zone_W (J : h.Peak) : h.zone J.val B.proposal = h.members J.val ∩ B.W :=
  h.zone_eq (h.peak J).1.1 B.sub

theorem deleted_pocket (busy : 0 < B.count (.inl J)) (mx : x ∈ B.pocket J busy)
    (my : y ∈ (B.pocket J busy).erase x)
    (cover : HasCover t.A (((B.pocket J busy).erase x).erase y)) :
    h.level x + h.level y < 2*k+1 := by
  obtain ⟨M,full⟩ := B.full_cover
  obtain ⟨v,mv,⟨R,away⟩,amount⟩ := B.partner full J
  have mz := B.anchor_mem busy
  rw [B.zone_W] at mz
  rw [pocket,B.zone_W] at mx my cover
  obtain ⟨N,localC⟩ := cover
  have small := Pf.join Deficit.cutout_sides localC away
  have cost : h.prices.level (B.anchor J busy) + h.prices.level v = h.prices.d := by
    rw [h.price_level,h.price_level,B.anchor_level]
    change _ = 2*(k:ℤ)+1
    exact_mod_cast amount
  have lt := Deficit.quartet full.1 mz mx my mv small.1 (B.counts.tight full)
    (h.admissible B.sub B.proposal).positive (h.pos (h.peak J).1) cost
    (fun _ m => h.feasible' _ _ (small.2 _ m).1)
  rw [h.price_level,h.price_level] at lt
  change _ < 2*(k:ℤ)+1 at lt
  exact_mod_cast lt


end Bag
end GMP.Panels.FrozenChart

