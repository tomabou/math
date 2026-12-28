import GMP.Recover.Service

/-!
# A full service assembled from the three fixed positions

The trial conversion increases the scalar price bound uniformly.
Neither its read-only directory nor its change of coordinates
requires additional amortized credit.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Near.Fixed

variable {S : Type} {f : S → Directory} (v : View Bit f) (E : Entry S)

def equipped (v : View Bit f) (A : Staged S) : Staged S :=
  ⟨corrected v A.entry,A.prime⟩

theorem Primed.renew {A : Staged S} {F G : Funds S} {h n : ℕ} {w : Face (Index n)}
    (p : Primed A F G h w) (v : View Bit f) (c : ℕ) :
    Primed (equipped v A) (F.renew c) (G.renew c) h w := by
  refine ⟨by simp [Funds.renew,p.price],?_,p.forget⟩
  intro s good
  obtain ⟨ready,paid⟩ := p.load s good
  exact ⟨ready,paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_right h
    (show F.price ≤ (F.renew c).price by dsimp [Funds.renew]; omega)) _)⟩

end GMP.Panels.Commit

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
variable {S : Type} {f₀ : S → Directory} {A : Staged S} {F : Funds S}

/-- Input contract of the conversion. It asks for ordinary entries only. -/
def Prior (A : Staged S) (F : Funds S) : Prop :=
  ∀ d < k+1, ∀ (b : Bool) (x y z : Commit.Index (numRows n m)),
    P.on x.2 → h.rank x.2 = (if b then d else d+1) →
    P.on y.2 → h.rank y.2 = (if b then d+1 else d) →
    P.on z.2 → h.rank z.2 = (if b then d+1 else d) →
    ∃ G, Primed A F G (k+1) (d,b,x,y,z) ∧ P.Adjacent A.entry G (d,b,x,y,z)

theorem prepared (v : View Bit f₀) (api : P.Prior A F)
    (U : P.Permission) (ok : Valid h L)
    (fixed : ∀ s, F.valid s → f₀ s = (L,h.pack.1.1))
    (c : ℕ) (rate : ∀ arg, (routeCode.run arg).2 ≤ c) :
    P.Service (equipped v A) (F.renew c) := by
  intro d lim b x y z a g live r hi e
  obtain ⟨G,p,w⟩ := api d lim b x y z a g live r hi e
  exact ⟨G.renew c,p.renew v c,P.from_adjacent v w U ok
    (fun s hs => fixed s (p.forget s hs).1) c rate⟩

end Scene
end GMP.Panels.FrozenChart

