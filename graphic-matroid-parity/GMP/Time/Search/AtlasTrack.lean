import GMP.Time.Search.AtlasRead

/-!
# The compressed path above a designated current owner
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

structure Track (s : Store) (K H : ℕ) (p : Tree) (a : Four) (t i h : ℕ) : Prop where
  tile : Tiling s K H p
  leaf : p.leaf i
  owner : t < 4
  present : noted s p a i t
  columns : 0 < h
  depth : p.depth i < 2^h

namespace Track

variable {a : Four} {t h : ℕ} (w : Track s K H p a t i h)
include w

theorem active (d : j < p.depth i) : marked s p a (p.up i j) :=
  ⟨t,w.owner,w.tile.up w.leaf.1 d w.present⟩

theorem bounded (d : j < p.depth i) :
    1 ≤ (score s p a (p.up i j)).1 ∧ (score s p a (p.up i j)).1 ≤ 4 :=
  score_bounds (w.tile.proper.ancestor w.leaf.1.2 d) (w.active d)

theorem endAt (d : p.depth i ≤ j) : score s p a (p.up i j) = (5,4) := by
  rw [(w.tile.proper.last w.leaf.1.2 j).mpr d]
  rfl

theorem monotone {k : ℕ} (u : j ≤ k) :
    (score s p a (p.up i j)).1 ≤ (score s p a (p.up i k)).1 ∧
    ((score s p a (p.up i j)).1 = (score s p a (p.up i k)).1 →
      (score s p a (p.up i j)).2 = (score s p a (p.up i k)).2) := by
  by_cases v : k < p.depth i
  · have small := u.trans_lt v
    have x := w.tile.proper.ancestor w.leaf.1.2 small
    have y := w.tile.proper.ancestor w.leaf.1.2 v
    have q := score_le a x y (fun _ => w.tile.in_chain w.leaf.1 v u)
    refine ⟨q.1,fun m => ?_⟩
    rw [score_eq _ _ x,score_eq _ _ y,q.2 m]
  rw [w.endAt (le_of_not_gt v)]
  by_cases z : j < p.depth i
  · have b := (w.bounded z).2
    simp only
    omega
  rw [w.endAt (le_of_not_gt z)]
  simp

def strip (w : Track s K H p a t i h) : Cliff.Strip where
  columns := h
  owner := t
  length := p.depth i
  node := p.up i
  score z := Atlas.score s p a (p.up i z)
  columns_pos := w.columns
  cap := w.depth
  last := w.tile.proper.last w.leaf.1.2
  off := fun _ q => w.endAt q
  active := fun _ q => w.bounded q
  mono := fun _ _ q => (w.monotone q).1
  stable := fun _ _ q => (w.monotone q).2

theorem simple : w.strip.Simple :=
  fun _ x _ y q => w.tile.proper.path_inj w.leaf.1.2 x y q

end Track

end GMP.Search.Atlas

