import GMP.Panels.TrialFirst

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

variable [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R] {p}

def Exhausted (B : h.Bag) (ε : Bool) :=
  ∀ q : (B.view ε).virtual.Path (k+1), ¬ h.central (q.pair (k+1)).1 (q.pair (k+1)).2

theorem Extension.bound (e : p.Extension B ε) (stop : Exhausted B ε) :
    Fintype.card R ≤ 2*(B.closed ε).card := by
  refine Subdivision.bound (p.divisible e.reg) (B.closed ε) p.hits ?_ ?_
  · intro S W m
    by_contra! avoid
    have on : (p.partOf S W).Enabled B ε := by
      refine ⟨fun i => e.enabled i.val ?_,fun z => e.fresh z.val⟩
      intro used
      exact avoid _ used ⟨i.val,i.property,rfl⟩
    obtain ⟨q,c⟩ := p.enter m on
    exact stop q c
  exact fun _ _ _ _ l r _ _ => e.together l r

end Sheet
end GMP.Panels.FrozenChart

