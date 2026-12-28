import GMP.Panels.KeyPrice
import GMP.Panels.DeletionPair
import GMP.Panels.BagExchange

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


theorem regular_W : Pf.value t B.W ≠ 0 := (h.pivot B.sub).mpr B.exchange.complete

theorem full_cover : ∃ M, OnSupport t B.W M := Pf.covered B.regular_W

theorem solution (z : h.Terminal) : ∃ C, B.Solves z C :=
  ⟨Pf.response t B.W (B.load z),fun _ nz => Pf.response_here nz,
    fun _ m => Pf.response_image (history_core _ h.ok).bi B.regular_W _ m⟩

theorem deleted_pair (mx : x ∈ B.W) (my : y ∈ B.W.erase x)
    (cover : HasCover t.A ((B.W.erase x).erase y)) :
    h.level x + h.level y ≤ 2*k+1 := by
  obtain ⟨M,full⟩ := B.full_cover
  obtain ⟨N,small⟩ := cover
  have le := Deficit.pair (B.counts.tight full) (h.admissible B.sub B.proposal).positive
    full.1 mx my small.1 (fun _ m => h.feasible' _ _ (small.2 _ m).1)
  rw [h.price_level,h.price_level] at le
  change _ ≤ 2*(k:ℤ)+1 at le
  exact_mod_cast le


end Bag
end GMP.Panels.FrozenChart

