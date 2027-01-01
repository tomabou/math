import FastLDMI.TimeSplit.Permutation

/-!
# The two orientations of a supported update

When the supported factor is on the query side, sort the query indices
and compress the support in that order. Repeated query indices cause
no increase of the coverage. In the opposite orientation the physical
order itself is already suitable.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}
open Finset
variable {s k r H : ℕ} {Z : Zones k p}

def side (H k : ℕ) := max 1 (min H k)

theorem side_pos (H k : ℕ) : 0 < side H k := Nat.le_max_left _ _

theorem Zones.Bounded.side {Z : Zones k p} (e : Zones.Bounded Z H) :
    Zones.Bounded Z (TimeSplit.side H k) := by
  intro j
  exact le_trans (le_min (e j) ((card_le_univ _).trans_eq (Fintype.card_fin _))) (le_max_right ..)

def sample (Z : Zones k n) (a : Fin p → Fin n) : Zones k p :=
  fun i j => Z i (a j)

theorem sample_convex (a : Fin p → Fin n) {Z : Zones k n} (c : Zones.Convex Z) :
    Zones.Convex (sample Z (a ∘ order a)) :=
  fun i _ _ _ g h => c i _ _ _ (monotone a g) (monotone a h)

theorem sample_bounded (a : Fin p → Fin n) {Z : Zones k n} (c : Zones.Bounded Z H) :
    Zones.Bounded (sample Z a) H := fun j => c (a j)

theorem sample_support (a : Fin p → Fin n) {Z : Zones k n} {Y : Rect K k n}
    (c : Zones.Support Z Y) : Zones.Support (sample Z a) (pickCols Y a) :=
  fun i j g => c i (a j) g

theorem pick_product (X : Rect K n k) (Y : Rect K k n) (a : Fin p → Fin n) :
    X * pickCols Y a = pickCols (X*Y) a := by
  ext i j
  rfl

omit [Field K] in
theorem unpermute (a : Fin p → Fin n) (Y : Rect K k n) :
    pickCols (pickCols Y (a ∘ (permute a).value.1)) (permute a).value.2 = pickCols Y a := by
  ext i j
  simp [pickCols,(permute_spec a).2.1]

def sampleRun (Z : Zones k n) (a : Fin p → Fin n) :=
  tabulate (Bound.given k) fun i => tabulate (Bound.given p) fun j =>
    ⟨Z i (a j),1+1+1+1+1+1⟩

def sortedKeys (a : Fin p → Fin n) (o : Fin p → Fin p) :=
  tabulate (Bound.given p) fun j => ⟨a (o j),1+1+1+1⟩

def queries (d : Bank) (H : ℕ) (Z : Zones k n)
    (X : Rect K n k) (Y : Rect K k n) (a : Fin p → Fin n) : Result (Mat K n p) :=
  let u := permute a
  let t := sortedKeys a u.value.1
  let e := sampleRun Z t.value
  let b := cols Y t.value
  let z := restricted d (side_pos H k) e.value X (Matrix.of b.value)
  let w := cols (Matrix.of z.value) u.value.2
  ⟨w.value,1+1+1+1+1+1+u.cost+1+t.cost+1+e.cost+1+b.cost+1+z.cost+1+w.cost⟩

def queriesCost (d : Bank) (K : Type) [Field K] (H : ℕ) (Z : Zones k n)
    (a : Fin p → Fin n) :=
  6 + (permute a).cost + 1 + loopCost p 4 + 1 + loopCost k (loopCost p 6) + 1 +
    loopCost k (loopCost p 6) + 1 +
      restrictedCost d K (side H k) n (sample Z (a ∘ order a)) + 1 + loopCost n (loopCost p 6)

theorem queries_eq (g : d.Good) (H : ℕ) {Z : Zones k n}
    (X : Rect K n k) (Y : Rect K k n) (a : Fin p → Fin n) (v : Zones.Support Z Y) :
    queries d H Z X Y a = ⟨pickCols (X*Y) a,queriesCost d K H Z a⟩ := by
  let t := a ∘ (permute a).value.1
  have s := restricted_eq g (side_pos H k) X (pickCols Y t) (sample_support t v)
  have kx : sortedKeys a (permute a).value.1 = ⟨t,loopCost p 4⟩ :=
    tabulate_uniform _ _ _
  have ex : sampleRun Z t = ⟨sample Z t,loopCost k (loopCost p 6)⟩ := by
    simp only [sampleRun,tabulate_uniform]; rfl
  have bx : cols Y t = ⟨pickCols Y t,loopCost k (loopCost p 6)⟩ := by
    simp only [cols,tabulate_uniform]; rfl
  simp only [queries,kx,ex,bx,show Matrix.of (pickCols Y t) = pickCols Y t from rfl,s,pick_product]
  simp only [cols,tabulate_uniform]
  congr 1
  · exact unpermute a (X*Y)
  · unfold t queriesCost
    rw [(permute_spec a).1]

end
end FastLDMI.TimeSplit
