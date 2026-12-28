import GMP.Recover.Payment
import GMP.Recover.Locations
import GMP.Panels.RealAccess

/-!
# Turning ordinary mixed contacts into the complete service

The setup keeps a fixed view of the charged trail table and metadata.
The first oracle is the ordinary, possibly state-changing reader for
two currently available addresses. Every trial is reduced to this case.
-/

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

open Commit

open GMP.Trail
variable {L : Library} {y u : Node n m} {l : ℕ} {w₁ w₂ : Row n m}


open GMP.Cost

variable {S : Type} {f₀ : S → Directory} {A : Entry S} {F : Funds S} {w₀ : Commit.Face (Commit.Index (numRows n m))}

/-- Valid only for adjacent active entries. No trial operation is assumed. -/
def Adjacent (A : Entry S) (F : Funds S) (w : Commit.Face (Commit.Index (numRows n m))) : Prop :=
  ∀ l < k+1, ∀ i j : Commit.Index (numRows n m), P.on i.2 → h.rank i.2 = l+1 →
    P.on j.2 → h.rank j.2 = l → Preloaded w i → Preloaded w j →
    Reads A F h.namesAt P.physical l i j

theorem adjacent_peer (api : P.Adjacent A F w₀) (lim : l < k+1)
    (live : P.on r) (peer : w ∈ P.peers r) {a : Commit.Index (numRows n m)}
    (on : P.on a.2) (rank : h.rank r = (if b then l else l+1))
    (other : h.rank a.2 = (if b then l+1 else l)) (loaded : Preloaded w₀ a) :
    Touch A F h.namesAt P.physical l b (false,w) a := by
  have active := ((P.peers_mem live).mp peer).2
  have eq := (P.peers_rank peer).trans rank
  cases b
  · exact api l lim (false,w) a active eq on other (.inl rfl) loaded
  exact api l lim a (false,w) on other active eq loaded (.inl rfl)

theorem from_adjacent (v : View Bit f₀) (api : P.Adjacent A F w₀)
    (U : P.Permission) (ok : Valid h L)
    (fixed : ∀ s, F.valid s → f₀ s = (L,h.pack.1.1))
    (c : ℕ) (rate : ∀ arg, (routeCode.run arg).2 ≤ c) :
    P.Serving (corrected v A) (F.renew c) w₀ := by
  constructor
  · intro l lim i j on rank live grade left right
    exact ordinary_read v c (api l lim i j on rank live grade left right)
  intro l lim b r i hard live on side rank other loaded
  have low (p : b = true) : h.rank r ≤ k := by rw [rank,ite_eq_left p]; omega
  obtain ⟨u,mem,v₁,mv,eq,val⟩ := P.addresses ok U live hard side low
  rw [val]
  exact trial_read v rate (fun s good => by rw [fixed s good]; exact eq)
    (P.adjacent_peer api lim live (P.peers_self r) on rank other loaded)
    (P.adjacent_peer api lim live mem on rank other loaded)
    (P.adjacent_peer api lim live mv on rank other loaded)

end Scene
end GMP.Panels.FrozenChart

