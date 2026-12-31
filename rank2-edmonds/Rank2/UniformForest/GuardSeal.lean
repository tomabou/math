import Rank2.UniformForest.InteriorTrail
import Rank2.Forest.LaneGuards

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue
open scoped Classical

namespace Protect
variable {D : Support m} {i j : Fin m} {z : Fin m → Fin 2}
    {l : Layout Y} {o : Ref Y}

open Duo

def steps (b : Branch m) : Trail.Path m :=
  ⟨b.center,fun i => (b.rows.read i).parent⟩

def area (b : Branch m) : Stream (Fin m) :=
  ⟨b.roots.count b.center,fun i => (b.roots.row b.center i.val).val.getD b.center⟩

def stamp : Receipt m p → Travel.Rules m p
  | .two i j c d => [.single (minor i j (.inl c) (.inl d))]
  | .self i c d => [.single (outward (.inl c) (.inl d) i i false)]
  | .locked b c i j tag =>
    let y := steps b
    let s := area b
    Trail.bad y s.size (.inl c) (.inl c) i j tag ::
      s.items.flatMap (Trail.cable y (.inl c) b.pin.get)

theorem knot {b : Branch m} (h : b.Binds T z) (j : Fin p) (i : Fin m) (hi : B i = true) :
    Trail.cable (steps b) (.inl j) b.pin.get i =
    Trail.cable (steps b) (.inl j) z i := by
  rw [Trail.cable,Trail.cable,h.pin i hi]

theorem exact_area {b : Branch m} (h : b.Binds T z) :
    area b = names (⟨m,b.roots,b.center,h.valid⟩ : Road m) := by
  change Stream.mk _ _ = Stream.mk _ _
  congr 1
  funext i
  rw [h.valid.row_of b.center i]
  rfl

theorem stamp_eq {s : Seal B (Fin p)} {v : Receipt m p} (h : Protects s v) :
    stamp v = s.guards .inl := by
  cases s with
  | two i j c d hi hj => rw [show v = _ from h];rfl
  | self i c d hi => rw [show v = _ from h];rfl
  | locked W D c a i j tag hw hi hj =>
    obtain ⟨b,rfl,hb⟩ := h
    let r : Road m := ⟨m,b.roots,b.center,hb.valid⟩
    have hr : r.Fits W := hb.area
    have ht : Trail.Exact (steps b) D := ⟨hb.root,hb.parent⟩
    rw [stamp,Seal.guards]
    rw [Trail.bad_eq ht hi hj (show count W ≤ (area b).size from hr.card.ge),
      ← Trail.tie_eq ht hr,exact_area hb]
    refine congrArg _ (List.flatMap_congr fun k hk => knot hb c k ?_)
    change k ∈ (names r).items at hk
    rw [listed hr,mem_ordered] at hk
    exact (Finset.mem_filter.mp hk).2

end Protect
end Rank2.UniformForest.Interior
