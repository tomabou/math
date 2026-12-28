import GMP.Time.Search.Stems

/-!
# A weighted split into at most five one-hole regions

The first three pieces are exterior to the quantile fork. Its own
two children supply the last two. Equality of the quantiles is
allowed without any bound on the multiplicity of a single edge.
-/

namespace GMP.Search.Parcel

open GMP.Cluster hiding Shape
open GMP.Search.Geometry

abbrev Group := Shape × Duo × Duo

def group (s : Store) (N : ℕ) (p : Shape) (e f : ℕ) : Group :=
  let z := GMP.Near.pivot s e f
  let w := shoulder s z p.2
  ((p.1,w),ribs s w z p.2 e,split s N z (residual w z p.2))

def part (t : Group) (j : ℕ) :=
  if j = 0 then t.1 else if j = 1 then t.2.1.1 else if j = 2 then t.2.1.2
  else if j = 3 then t.2.2.1 else t.2.2.2

structure Refines (s : Store) (K H : ℕ) (p : Shape) (e f : ℕ) (t : Group) : Prop where
  each : ∀ j < 5, Piece s K H p e f (part t j)
  cover : ∀ x, bit s t.1 x + (bit s t.2.1.1 x + bit s t.2.1.2 x) +
    (bit s t.2.2.1 x + bit s t.2.2.2 x) = bit s p x

variable {s : Store} {N K H u v w z e f x j k : ℕ} {p : Shape} {t : Group}
  (l : GMP.Near.Physical s N K H)
include l

theorem nested_port (_g : Good s K p) (hw : Valid K w) (up : ancestor s p.1 w)
    (hv : Valid K v) (down : ancestor s w v) (lt : v < w) : p.1 ≠ v := by
  intro eq
  exact lt.ne (l.same hv hw (eq ▸ up) down)

theorem arms (h : Fork s K p e f z) (a : Projection s K p z w) :
    let b := ribs s w z p.2 e
    Piece s K H p e f b.1 ∧ Piece s K H p e f b.2 := by
  by_cases eq : w = z
  · rw [ribs,ite_eq_left eq]
    exact ⟨h.padding l a,h.padding l a⟩
  rw [ribs,ite_eq_right eq]
  have q := distinct_ports l h a eq
  have left : Good s K (along s w e,z) := ⟨q.lvalid,.inr ⟨q.lv,q.zone⟩⟩
  have right : Good s K (across s w e,p.2) := ⟨q.rvalid,.inr ⟨q.rv,q.void⟩⟩
  have aL : away s z (along s w e,z) := fun _ m => m.2
  have aR : away s z (across s w e,p.2) :=
    fun _ m k => q.disjoint _ (q.zone.owns k) m.1
  exact ⟨⟨left,descends l h.ok left (a.above.trans q.first)
    (nested_port l h.ok a.valid a.above q.lvalid q.first q.lower),aL.light h.ownsLeft h.ownsRight⟩,
    ⟨right,descends l h.ok right (a.above.trans q.second)
    (nested_port l h.ok a.valid a.above q.rvalid q.second q.other),aR.light h.ownsLeft h.ownsRight⟩⟩

theorem halves (h : Fork s K p e f z) (large : Large s p)
    (below : underneath s K z v) (ne : z ≠ v) :
    let b := split s N z v
    Piece s K H p e f b.1 ∧ Piece s K H p e f b.2 := by
  by_cases branch : N < z
  · obtain ⟨le,ri⟩ := h.straddles l branch
    rw [split,ite_eq_left branch]
    refine ⟨⟨clip_good l h.valid below ne branch false,
      clip_deeper l h.ok h.valid h.above below ne branch false,.inr (.inl ?_)⟩,
      ⟨clip_good l h.valid below ne branch true,
      clip_deeper l h.ok h.valid h.above below ne branch true,.inr (.inr (.inl ?_))⟩⟩
    · intro x hx
      exact ((l.left h.valid branch).mp hx.1).2.trans_le ri
    intro x hx
    exact le.trans_le ((l.right h.valid branch).mp hx.1).2
  rw [split,ite_eq_right branch]
  have topNe : p.1 ≠ z := fun eq => branch (eq ▸ branching l large)
  have left : Good s K (z,0) := Good.whole h.valid _
  have right : Good s K (z,z) := ⟨h.valid,.inr ⟨h.valid,ancestor.refl _ _⟩⟩
  refine ⟨⟨left,descends l h.ok left h.above topNe,.inr (.inr (.inr ?_))⟩,
    ⟨right,descends l h.ok right h.above topNe,.inl fun t m => (null _ _ _ m).elim⟩⟩
  rintro ⟨x,y,lt,hx,hy⟩
  exact lt.ne (singleton l (le_of_not_gt branch) _ _ hx hy)

theorem refines (g : Good s K p) (large : Large s p)
    (a : region s p e) (b : region s p f) (order : e ≤ f) :
    Refines s K H p e f (group s N p e f) := by
  have fork := find l g a b order
  have proj := fork.project l
  obtain ⟨below,ne⟩ := center_good fork proj
  have pair := arms l fork proj
  have sides := halves l fork large below ne
  constructor
  · intro j hj
    interval_cases j
    · exact fork.outer l proj
    · exact pair.1
    · exact pair.2
    · exact sides.1
    exact sides.2
  intro x
  simp only [group]
  rw [split_sum l fork.valid below ne x, add_assoc, ribs_sum l fork proj,
    peel l proj.above proj.bottom]

omit l in
theorem Refines.single (r : Refines s K H p e f t) (x : ℕ) :
    (region s p x → ∃! j, j < 5 ∧ region s (part t j) x) ∧
    (∀ j < 5, region s (part t j) x → region s p x) := by
  have total := r.cover x
  have bound := bit_bound s p x
  have sub (j) (hj : j < 5) (m : region s (part t j) x) : region s p x := by
    rw [← bit_one] at m ⊢
    interval_cases j <;> norm_num [part] at m <;> omega
  refine ⟨fun inside => ?_,sub⟩
  rw [← bit_one] at inside
  have unique (j k) (hj : j < 5) (hk : k < 5)
      (a : bit s (part t j) x = 1) (b : bit s (part t k) x = 1) : j = k := by
    interval_cases j <;> interval_cases k <;> norm_num [part] at a b ⊢ <;> omega
  have hit : ∃ j, j < 5 ∧ bit s (part t j) x = 1 := by
    by_contra! h
    have zero (j) (hj : j < 5) : bit s (part t j) x = 0 := by
      have := h j hj
      have := bit_bound s (part t j) x
      omega
    have h0 : bit s t.1 x = 0 := zero 0 (by decide)
    have h1 : bit s t.2.1.1 x = 0 := zero 1 (by decide)
    have h2 : bit s t.2.1.2 x = 0 := zero 2 (by decide)
    have h3 : bit s t.2.2.1 x = 0 := zero 3 (by decide)
    have h4 : bit s t.2.2.2 x = 0 := zero 4 (by decide)
    omega
  obtain ⟨j,hj,a⟩ := hit
  exact ⟨j,⟨hj,bit_one.mp a⟩,fun k h => unique _ _ h.1 hj (bit_one.mpr h.2) a⟩

end GMP.Search.Parcel

