import GMP.Near.Filter.Pack

/-!
# The coordinates of a boundary witness and a representative
-/

namespace GMP.Near.Filter

open GMP.Near.Reps
open GMP.Near.Index (Features Form Similar Rule)
open GMP.Near.Aggregate (Choice)

def row (d : Cell.Chart) (i : ℕ) : Bins.Row := (d.2.2,Cell.label d i,Cell.raw d i)
def parity (d : Cell.Chart) (q : Query) (i : ℕ) := raw (Cell.raw d i,q)

def edgeSize := 68

def edge (d : Cell.Chart) : Features := fun i j h k t =>
  if t < 2 then h else if t < 4 then k else
  if t < 36 then coordinate (Cell.raw d i) (t-4) else coordinate (Cell.raw d j) (t-36)

def edgeBound (q : Query) (x t : ℕ) :=
  if t < 4 then x+t%2 else
  if t < 36 then threshold q (t-4) else threshold q (t-36)

def repSize (k : ℕ) := 34+k

def rep (d : Cell.Chart) (f : Descriptor) : Features := fun i _ h _ t =>
  if t < 2 then h else if t < 34 then coordinate (Cell.raw d i) (t-2)
  else f (row d i) (t-34)

def repBound (q : Query) (x : ℕ) (w : ℕ → ℕ) (t : ℕ) :=
  if t < 2 then x+t else if t < 34 then threshold q (t-2) else w (t-34)

def permanent (d : Cell.Chart) (u : Index.Plan) (P : ℕ → Prop) : Form :=
  ⟨u,edge d,false,P⟩

def transient (d : Cell.Chart) (u : Index.Plan) (f : Descriptor) : Form :=
  ⟨u,rep d f,true,fun _ => True⟩

variable {d : Cell.Chart} {p : Palette} {w z : Geo.Tag} {x k i j : ℕ}
  {f : Descriptor} {r : ℕ → ℕ} {q : Query} {u : Index.Plan} {P : ℕ → Prop}

theorem exclusion {a b : ℕ} (l : a < x ↔ b < x) (h : a < x+1 ↔ b < x+1) :
    a ≠ x ↔ b ≠ x := by omega

def Common (d : Cell.Chart) (q : Query) (p : Palette) (x i j : ℕ) :=
  (hue p i ≠ x ↔ hue p j ≠ x) ∧ parity d q i = parity d q j

theorem edges (size : u.dim.k = edgeSize)
    (h : Similar (permanent d u P) p (edgeBound q x) w z) :
    Common d q p x w.2.2.1 z.2.2.1 ∧ Common d q p x w.2.2.2 z.2.2.2 := by
  have same := h
  unfold Similar permanent at same
  simp only [size,edgeSize,Index.keys] at same
  refine ⟨⟨exclusion (same 0 (by decide)) (same 1 (by decide)),?_⟩,
    ⟨exclusion (same 2 (by decide)) (same 3 (by decide)),?_⟩⟩
  · apply Aligned.same
    intro i hi
    have y := same (4+i) (by omega)
    simpa only [edge,edgeBound,ite_eq_right (by omega : ¬4+i < 2),
      ite_eq_right (by omega : ¬4+i < 4),ite_eq_left (by omega : 4+i < 36),
      Nat.add_sub_cancel_left] using y
  apply Aligned.same
  intro i hi
  have y := same (36+i) (by omega)
  simpa only [edge,edgeBound,ite_eq_right (by omega : ¬36+i < 2),
    ite_eq_right (by omega : ¬36+i < 4),ite_eq_right (by omega : ¬36+i < 36),
    Nat.add_sub_cancel_left] using y

theorem reps (size : u.dim.k = repSize k)
    (h : Similar (transient d u f) p (repBound q x r) w z) :
    Common d q p x w.2.2.1 z.2.2.1 ∧
    ∀ i < k, f (row d w.2.2.1) i < r i ↔ f (row d z.2.2.1) i < r i := by
  unfold Similar transient at h
  simp only [size,repSize,Index.keys] at h
  refine ⟨⟨exclusion (h 0 (by omega)) (h 1 (by omega)),?_⟩,?_⟩
  · apply Aligned.same
    intro i hi
    have y := h (2+i) (by omega)
    simpa only [rep,repBound,ite_eq_right (by omega : ¬2+i < 2),
      ite_eq_left (by omega : 2+i < 34),Nat.add_sub_cancel_left] using y
  intro i hi
  have y := h (34+i) (by omega)
  simpa only [rep,repBound,ite_eq_right (by omega : ¬34+i < 2),
    ite_eq_right (by omega : ¬34+i < 34),Nat.add_sub_cancel_left] using y

end GMP.Near.Filter

/-!
# Specialization to one owner
-/

namespace GMP.Near.Filter

open GMP.Near.Aggregate (Choice copy)
open GMP.Near.Bins (Snapshot Feed File Cuts Depot)
open GMP.Near.Short (Columns Menu)

variable {E : Type} {d : Cell.Chart} {p : Pack E} {S : Snapshot E} {s : File}
  {U : Menu} {e : E} {k i j C : ℕ} {f : Descriptor} {q : Query} {x : Choice}

def Listed (d : Cell.Chart) (s : File) :=
  ∀ i < Cell.length d, ∃ j < Bins.entries s, Bins.record s j = row d i

def Encoding (p : Pack E) (d : Cell.Chart) (e : E) (f : Descriptor) (C : ℕ) :=
  ∀ j < Cell.length d, ∀ i < p.k, let z := p.axis (e,i,row d j)
    z.1 = f (row d j) i ∧ z.2 ≤ C

def wanted (U : Menu) (q : Query) (x : Choice) (d : Cell.Chart) (i : ℕ) :=
  accepted U x q.1 q.2 (row d i)

def cutValue (p : Pack E) (d : Cell.Chart) (e : E) (q : Query) (x : Choice) (i : ℕ) :=
  (p.cut (e,i,d.2.2,x,q.2)).1

structure Demand (p : Pack E) (d : Cell.Chart) (e : E) (f : Descriptor) (q : Query)
    (x : Choice) (P : ℕ → Prop) (C : ℕ) : Prop where
  cuts : 0 < Cell.length d → ∀ i < p.k, (p.cut (e,i,d.2.2,x,q.2)).2 ≤ C
  test : ∀ j < Cell.length d, let z := p.test (e,row d j,x,q.2)
    (z.1 = true ↔ P j) ∧ z.2 ≤ C
  same : ∀ i < Cell.length d, ∀ j < Cell.length d, parity d q i = parity d q j →
    (∀ l < p.k, let t := cutValue p d e q x l
      f (row d i) l < t ↔ f (row d j) l < t) → (P i ↔ P j)

theorem Listed.make {y : Feed} {z : Depot} (h : Short.Charted y z d.2.1 k)
    (hu : d.2.2 < Bins.owners (Bins.file z)) : Listed d (Bins.file z) := by
  intro i hi
  obtain ⟨lt,eq⟩ := Short.occurrence h.stock hu (hi.trans_le (h.limit hu))
  exact ⟨_,lt,Prod.ext eq (Prod.ext (h.label hu hi).symm (h.original hu hi).symm)⟩

theorem Listed.encoding (h : Listed d s) (v : Encoded p S s f C) (ok : S.valid e) :
    Encoding p d e f C := by
  intro i hi l hl
  obtain ⟨j,hj,y⟩ := h i hi
  rw [← y]
  exact v e ok _ hj _ hl

theorem Listed.demand (h : Listed d s) (v : Offered p s f U x q.1 q.2 e C) :
    Demand p d e f q x (wanted U q x d) C := by
  constructor
  · intro pos i hi
    obtain ⟨j,hj,y⟩ := h 0 pos
    have w := v.cuts j hj i hi
    rw [Bins.owner,y] at w
    exact w
  · intro i hi
    obtain ⟨j,hj,y⟩ := h i hi
    have w := v.test j hj
    rw [y] at w
    exact w
  intro i hi j hj eq same
  obtain ⟨a,ha,y⟩ := h i hi
  obtain ⟨b,hb,z⟩ := h j hj
  have w := v.same _ ha _ hb (by rw [Bins.owner,Bins.owner,y,z]; rfl)
  rw [y,z] at w
  exact w eq same

end GMP.Near.Filter

namespace GMP.Near.Filter

open GMP.Near.Aggregate (Choice copy)
open GMP.Near.Bins (Cuts Depot)
open GMP.Near.Short (Menu)

def permits (U : Menu) (x : Choice) (d : Cell.Chart) (i : ℕ) (b : Bool) :=
  U.positive (copy x b) (Cell.label d i) (Cell.raw d i)

def Either (U : Menu) (x : Choice) (d : Cell.Chart) :=
  ∀ i < Cell.length d, permits U x d i false ∨ permits U x d i true

variable {d : Cell.Chart} {z : Depot} {c : Cuts} {U : Menu} {q : Query}
  {x : Choice} {i j : ℕ}

theorem Listed.pair (v : Listed d (Bins.file z)) (o : Short.Ordered U z c)
    (valid : ∀ b, copy x b < U.copies) (a : i < Cell.length d) (b : j < Cell.length d)
    (same : Cell.Alike d c i j) (l : Bool) : permits U x d i l ↔ permits U x d j l := by
  obtain ⟨r,hr,eq⟩ := v i a
  obtain ⟨s,hs,eq'⟩ := v j b
  have agree : Bins.Agree (z,c) r s := by
    simp only [Bins.Agree,Bins.owner,Bins.value,eq,eq']
    exact ⟨rfl,same⟩
  have w := o.rule.same (copy x l) (valid l) _ _ hr hs agree
  change Short.accepted U z (copy x l) r ↔ Short.accepted U z (copy x l) s at w
  rw [Short.accepted,Short.accepted,Bins.row,Bins.row,eq,eq'] at w
  exact w

theorem Listed.inference (v : Listed d (Bins.file z)) (a : Cell.Proper d)
    (o : Short.Ordered U z c) (valid : ∀ b, copy x b < U.copies)
    (choices : Either U x d) (q : Query) :
    Reps.Inference d c (parity d q) (wanted U q x d) := by
  refine ⟨a,o.table.correct.2 d.2.2,?_,?_⟩
  · intro i hi j hj same eq
    change permits U x d i (parity d q i) → permits U x d j (parity d q j)
    rw [eq]
    exact (v.pair o valid hi hj same _).mp
  intro i hi j hj same ne
  change permits U x d i (parity d q i) ∨ permits U x d j (parity d q j)
  rw [← v.pair o valid hi hj same (parity d q j)]
  have either := choices i hi
  cases h : parity d q i <;> cases k : parity d q j <;>
    first | exact either | exact either.symm | exact (ne (h.trans k.symm)).elim

end GMP.Near.Filter
