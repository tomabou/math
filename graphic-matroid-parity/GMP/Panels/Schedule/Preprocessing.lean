import GMP.Panels.Schedule.Assemble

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

open Commit

open GMP.Cost GMP.Reduction.ArrayCode Kernel


variable (ε : Bool) {r : Kernel.Params} {L : GMP.Trail.Library} {c : ℕ}

theorem prepare_out
    (issued : (GMP.Trail.prepare (GMP.Trail.source h)).1 = L ∧
      (GMP.Trail.prepare (GMP.Trail.source h)).2 ≤ c)
    (length : r.1 = 2*k+1) :
    (Kernel.prepare (h.feed ε r)).1 = ((h.assets r.2.1,h.frozenInput ε),h.pre ε r L) ∧
      (Kernel.prepare (h.feed ε r)).2 ≤ 255+2072*GMP.Tree.capacity n m+c := by
  obtain ⟨same,price⟩ := h.parts_correct ε issued length
  unfold Kernel.prepare
  rw [h.stamp_feed]
  change built (h.stamped ε r,(parts (h.stamped ε r)).1) = _ ∧
    6+(parts (h.stamped ε r)).2+1 ≤ _
  rw [same]
  exact ⟨rfl,by omega⟩

theorem prepare_specification :
    ∃ C, ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : State (Node n m) Bit} {a : Frozen.Archive} (h : FrozenChart G s t k a),
      Change.Lineage G.matrix s t h.code →
      ∀ ε (r : Kernel.Params), r.1 = 2*k+1 →
      ∃ L, GMP.Trail.Valid h L ∧
        (Kernel.prepare (h.feed ε r)).1 = ((h.assets r.2.1,h.frozenInput ε),h.pre ε r L) ∧
        (Kernel.prepare (h.feed ε r)).2 ≤
          C*(1+GMP.Tree.capacity n m)*(1+GMP.Time.width (GMP.Tree.capacity n m)) := by
  obtain ⟨c,sketch⟩ := GMP.Trail.service
  refine ⟨c+2072,?_⟩
  intro n m k G s t a h line ε r length
  obtain ⟨valid,price⟩ := sketch h line
  obtain ⟨shape,pay⟩ := h.prepare_out ε ⟨rfl,price⟩ length
  refine ⟨_,valid,shape,pay.trans ?_⟩
  rw [Nat.add_mul c,Nat.add_mul (c*_),Nat.mul_add 2072,Nat.mul_one]
  exact (Nat.add_le_add_left
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _).trans' (by omega)

end GMP.Panels.FrozenChart

