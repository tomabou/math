import GMP.Near.Contact.Cross
import GMP.Near.Short.Tests

/-!
# Four row ranks and eight column ranks

The ordered words here have fixed length. They are the ranks of the
permanent tokens in the actual initial tour.
-/

namespace GMP.Near.Contact

open GMP.Queries.Digit GMP.Tour GMP.Queries GMP.Near.Fixed

abbrev Pair := ℕ × ℕ
abbrev Words := Tracks.Pairs
abbrev Long := Tracks.Rays

def edgeWords (n : ℕ) (d : Pair) : Words := (token n d.1,token n d.2)

def ranked (z : Points × Words) : Radix.Key :=
  let p := rankAt z.1
  (p z.2.1.1,p z.2.1.2,p z.2.2.1,p z.2.2.2)

def columns (z : Points × Long) : Short.Columns :=
  (ranked (z.1,z.2.1),ranked (z.1,z.2.2))

def rankedCode : Formula Bit ranked := by fixed_formula
def columnsCode : Formula Bit columns := by fixed_formula [rankedCode]
def edgeCode : Formula Bit (fun z : ℕ × Pair => edgeWords z.1 z.2) := by
  fixed_formula [Cords.spanCode]

theorem raw (p : Points) (x : Words) (y : Long) :
    Short.raw false (ranked (p,x)) (columns (p,y)) = Cords.both (rankAt p) x y := rfl

private theorem sum {A : Type} (f g : A → Bit) (xs : List A) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact add_add_add_comm _ _ _ _

theorem transpose (xs ys : List ℕ) : query true id xs ys = query false id ys xs := by
  induction ys with
  | nil =>
    have z : test false id [] = fun _ => 0 := rfl
    simp [query,z]
  | cons y ys ih =>
    rw [query,List.map_cons,List.sum_cons,show (ys.map (test true id xs)).sum = _ from ih]
    unfold query
    have step : test false id (y::ys) = fun x => cmp false y x + test false id ys x := by
      funext x
      simp only [test,List.map_cons,List.sum_cons,id]
    rw [step,sum]
    rfl

theorem backwards (p : Points) (x y z : Words) :
    Short.raw true (ranked (p,x)) (columns (p,y,z)) =
      Cords.touch (rankAt p) y x + Cords.touch (rankAt p) z x := by
  rw [Short.raw,transpose,Short.eight]
  let a := Short.four (ranked (p,y))
  let b := Short.four (ranked (p,z))
  have step : test false id (a ++ b) =
      fun i => test false id a i + test false id b i := by
    funext i
    simp only [test,List.map_append,List.sum_append]
  change query false id (a ++ b) _ = _
  rw [query,step,sum]
  rfl

theorem bit (rev : Bool) (r : Radix.Key) (c : Short.Columns) :
    Cluster.flag (Short.rawBit rev r c = true) = Short.raw rev r c :=
  (by decide : ∀ x : Bit, Cluster.flag (decide (x = 1) = true) = x) _

end GMP.Near.Contact

/-!
# Fixed scalar rows for the two directions

Each point row contains two leaf numbers. Each path row has
space for four chords. Repeating a token pads an unused chord.
-/

namespace GMP.Near.Contact

open GMP.Queries.Digit GMP.Near.Fixed GMP.Tour

def PointsOK (n m : ℕ) (a : Array Tree.Row) (d : Pair) :=
  Point n m a d.1 ∧ Point n m a d.2

def Fits (n m : ℕ) (x : Words) := Way n m x.1 ∧ Way n m x.2
def FitsAll (n m : ℕ) (x : Long) := Fits n m x.1 ∧ Fits n m x.2

def pad (_ : Cluster.Store × ℕ × Pair) := zeros 4
def finish (_ : Base × ℕ × Long) := ()

def padCode : Formula Bit pad := by
  have h : GMP.Cost.Scalar Bit (Cluster.Pairs 4) := Cluster.Tuple.scalar (.pair .index .index) _
  exact .pure h (.lit h (zeros 4))

def finishCode : Formula Bit finish := .pure .unit (.lit .unit ())

def points (z : Cluster.Store × ℕ × Pair) : Row 4 :=
  let b := z.1.1.1
  (z.2.1,b[z.2.2.1]?.getD 0,b[z.2.2.2]?.getD 0,pad z)

def stops (z : Base × Chord) := (site (z.1,z.2.1),site (z.1,z.2.2))

def paths (z : Base × ℕ × Long) : Row 4 :=
  let u := z.1
  let x := z.2.2
  (z.2.1,1,1,stops (u,x.1.1),stops (u,x.1.2),stops (u,x.2.1),stops (u,x.2.2),finish z)

def pointsCode : Formula Bit points := by fixed_formula [padCode]
def stopsCode : Formula Bit stops := by fixed_formula [siteCode]
def pathsCode : Formula Bit paths := by fixed_formula [stopsCode,finishCode]

variable {n m e t M i : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {a : Array Tree.Row} {v : Chord} {c : Cluster.Store} {p : Points} {u : Base}
    {x : Words} {y : Long} {d : Pair}

theorem empty_fits (n m : ℕ) : Fits n m (Cords.empty n) := by
  have lt : n < room n m := by unfold room; omega
  exact ⟨⟨lt,lt⟩,lt,lt⟩

theorem PointsOK.words (h : PointsOK n m a d) : Fits n m (edgeWords n d) :=
  ⟨h.1.allowed,h.2.allowed⟩

theorem Context.points (h : Context G s a u c p) (hi : i < M) (ok : PointsOK n m a d) :
    Legal n M (points (c,i,d)) := by
  refine ⟨hi,h.leaf ok.1,h.leaf ok.2,?_⟩
  intro z hz
  have eq : z = (1,1) := by
    change z ∈ [(1,1),(1,1),(1,1),(1,1)] at hz
    simpa using hz
  subst z
  change Cluster.Valid _ 1 ∧ Cluster.Valid _ 1
  unfold Cluster.Valid
  omega

theorem Context.bounds (h : Context G s a u c p) (v : Chord) :
    Cluster.Valid (2*n+2) (stops (u,v)).1 ∧ Cluster.Valid (2*n+2) (stops (u,v)).2 :=
  ⟨h.vertex _,h.vertex _⟩

theorem Context.paths (h : Context G s a u c p) (hi : i < M) (y : Long) :
    Legal n M (paths (u,i,y)) := by
  have one : Cluster.Valid (2*n+1) 1 := ⟨le_rfl,by omega⟩
  refine ⟨hi,one,one,?_⟩
  intro z hz
  change z ∈ [stops (u,y.1.1),stops (u,y.1.2),stops (u,y.2.1),stops (u,y.2.2)] at hz
  simp at hz
  rcases hz with rfl|rfl|rfl|rfl <;> exact h.bounds _

end GMP.Near.Contact

/-!
# Equality between a cluster test and the twelve-rank parity

In the reverse direction the physical row has two chords, and
the query has two points. The comparison orientation is free if
none of the endpoints belongs to either specified tree position.
-/

namespace GMP.Near.Contact

open GMP.Queries.Digit GMP.Tour

variable {n m e i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {a : Array Tree.Row} {c : Cluster.Store} {p : Points} {u : Base}
    {x : Words} {y : Long} {d : Pair}

def evaluatePair (r : ℕ → ℕ) (v : Chord) (x : Words) :=
  weight r v x.1 + weight r v x.2

theorem Context.path_sum (h : Context G s a u c p) (point : Point n m a e)
    (ok : FitsAll n m y) (j : ℕ) :
    evaluate c (Contact.paths (u,j,y)).2.2.2 (Cluster.leaf c e).1 =
      evaluatePair (rankAt p) (token n e) y.1 + evaluatePair (rankAt p) (token n e) y.2 := by
  change Cluster.crossing c (Cluster.leaf c e).1 (site (u,y.1.1.1)) (site (u,y.1.1.2)) +
      (Cluster.crossing c (Cluster.leaf c e).1 (site (u,y.1.2.1)) (site (u,y.1.2.2)) +
      (Cluster.crossing c (Cluster.leaf c e).1 (site (u,y.2.1.1)) (site (u,y.2.1.2)) +
      (Cluster.crossing c (Cluster.leaf c e).1 (site (u,y.2.2.1)) (site (u,y.2.2.2)) + 0))) = _
  rw [h.cross point ok.1.1,h.cross point ok.1.2,h.cross point ok.2.1,h.cross point ok.2.2,
    add_zero,← add_assoc]
  rfl

theorem paired (r : ℕ → ℕ) (x y : Words) :
    evaluatePair r x.1 y + evaluatePair r x.2 y = Cords.touch r x y := by
  rw [Cords.split_edges,evaluatePair,evaluatePair,add_add_add_comm]
  rfl

theorem Context.two (h : Context G s a u c p) (point : PointsOK n m a d)
    (ok : FitsAll n m y) (i j : ℕ) :
    two c (Contact.points (c,i,d)) (Contact.paths (u,j,y)) = Cords.both (rankAt p) (edgeWords n d) y := by
  change evaluate c (Contact.paths (u,j,y)).2.2.2 (Cluster.leaf c d.1).1 +
    evaluate c (Contact.paths (u,j,y)).2.2.2 (Cluster.leaf c d.2).1 = _
  rw [h.path_sum point.1 ok,h.path_sum point.2 ok,add_add_add_comm]
  exact (congrArg₂ (· + ·) (paired _ (edgeWords n d) y.1) (paired _ (edgeWords n d) y.2)).trans
    (Cords.split_columns _ _ _ _).symm

theorem Context.forward (h : Context G s a u c p) (point : PointsOK n m a d)
    (ok : FitsAll n m y) (i j : ℕ) :
    alpha true c (Contact.points (c,i,d)) (Contact.paths (u,j,y)) =
      Cluster.flag (Short.rawBit false (ranked (p,edgeWords n d)) (columns (p,y)) = true) := by
  rw [bit,raw]
  exact h.two point ok i j

def Apart (n : ℕ) (d : Pair) (x : Words) :=
  ∀ e, e = d.1 ∨ e = d.2 → ∀ v, v = x.1 ∨ v = x.2 → e = 0 ∨ Disjoint (token n e) v

theorem Context.turn_pair (h : Context G s a u c p) (point : PointsOK n m a d)
    (ok : Fits n m x) (apart : Apart n d x) :
    Cords.touch (rankAt p) (edgeWords n d) x = Cords.touch (rankAt p) x (edgeWords n d) := by
  rw [Cords.split_edges,Cords.split_edges]
  change (weight (rankAt p) (token n d.1) x.1 + weight (rankAt p) (token n d.2) x.1) +
    (weight (rankAt p) (token n d.1) x.2 + weight (rankAt p) (token n d.2) x.2) = _
  rw [h.turn point.1 ok.1 (apart _ (.inl rfl) _ (.inl rfl)),
      h.turn point.1 ok.2 (apart _ (.inl rfl) _ (.inr rfl)),
      h.turn point.2 ok.1 (apart _ (.inr rfl) _ (.inl rfl)),
      h.turn point.2 ok.2 (apart _ (.inr rfl) _ (.inr rfl)),add_add_add_comm]
  rfl

end GMP.Near.Contact

namespace GMP.Near.Contact

open GMP.Tour

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {a : Array Tree.Row} {c : Cluster.Store} {p : Points} {u : Base}
    {x : Words} {d : Pair} {rev : Bool}

def padded (n : ℕ) (x : Words) : Long := (x,Cords.empty n)

theorem Context.backward (h : Context G s a u c p) (point : PointsOK n m a d)
    (ok : Fits n m x) (apart : rev = false → Apart n d x) (i j : ℕ) :
    alpha false c (Contact.paths (u,i,padded n x)) (Contact.points (c,j,d)) =
      Cluster.flag (Short.rawBit rev (ranked (p,x))
        (columns (p,padded n (edgeWords n d))) = true) := by
  have many : FitsAll n m (padded n x) := ⟨ok,empty_fits _ _⟩
  rw [bit,alpha,ite_eq_right Bool.false_ne_true,h.two point many,padded,Cords.split_columns,
    Cords.padded,add_zero]
  cases rev
  · rw [raw,padded,Cords.split_columns,Cords.padded,add_zero]
    exact h.turn_pair point ok (apart rfl)
  rw [padded,backwards,Cords.blank,add_zero]

theorem rank_lt (h : Context G s a u c p) {i : ℕ} (hi : i < room n m) :
    rankAt p i < room n m := by
  obtain ⟨_,showing⟩ := h.order
  obtain ⟨_,order⟩ := showing.ordered.order
  exact order.perm.forward _ hi

theorem Context.limit (h : Context G s a u c p) (ok : Fits n m x) :
    ∀ t < 4, Bins.axis (ranked (p,x)) t < room n m := by
  intro t ht
  interval_cases t
  · exact rank_lt h ok.1.1
  · exact rank_lt h ok.1.2
  · exact rank_lt h ok.2.1
  · exact rank_lt h ok.2.2

end GMP.Near.Contact

/-!
# Actual rows and column requests

The orientation flag selects the used projections. The remaining
slots need no validity condition. The first integer in a label
or request is its zero-based rectangle number.
-/

namespace GMP.Near.Contact

open GMP.Queries.Digit GMP.Near.Fixed GMP.Tour

abbrev Terrain := Base × Cluster.Store × Points
abbrev Label := ℕ × Pair × Words
abbrev Request := ℕ × Pair × Long

def makeRow (forward : Bool) (z : Terrain × Label) : Row 4 :=
  if forward then points (z.1.2.1,z.2.1,z.2.2.1)
  else paths (z.1.1,z.2.1,padded z.1.1.1.1 z.2.2.2)

def rowRanks (forward : Bool) (z : Terrain × Label) : Radix.Key :=
  if forward then ranked (z.1.2.2,edgeWords z.1.1.1.1 z.2.2.1)
  else ranked (z.1.2.2,z.2.2.2)

def makeColumn (forward : Bool) (z : Terrain × Request) : Row 4 :=
  if forward then paths (z.1.1,z.2.1,z.2.2.2)
  else points (z.1.2.1,z.2.1,z.2.2.1)

def columnRanks (forward : Bool) (z : Terrain × Request) : Short.Columns :=
  if forward then columns (z.1.2.2,z.2.2.2)
  else columns (z.1.2.2,padded z.1.1.1.1 (edgeWords z.1.1.1.1 z.2.2.1))

def padPair (z : ℕ × Words) := padded z.1 z.2
def asWords (z : ℕ × Pair) := edgeWords z.1 z.2
def padPairCode : Formula Bit padPair := by fixed_formula
def asWordsCode : Formula Bit asWords := edgeCode

def rowCode (f : Bool) : Formula Bit (makeRow f) := by
  cases f
  · change Formula Bit (fun z : Terrain × Label => paths (z.1.1,z.2.1,padPair (z.1.1.1.1,z.2.2.2)))
    have op := Formula.focus (h := fun z : Terrain × Label => (z.1.1.1.1,z.2.2.2))
      (by certify_cost) padPairCode
    exact Formula.save op (Formula.focus
      (h := fun z : (Terrain × Label) × Long => (z.1.1.1,z.1.2.1,z.2)) (by certify_cost) pathsCode)
  exact Formula.focus (h := fun z : Terrain × Label => (z.1.2.1,z.2.1,z.2.2.1))
    (by certify_cost) pointsCode

def rankCode (f : Bool) : Formula Bit (rowRanks f) := by
  cases f
  · exact Formula.focus (h := fun z : Terrain × Label => (z.1.2.2,z.2.2.2))
      (by certify_cost) rankedCode
  have op := Formula.focus (h := fun z : Terrain × Label => (z.1.1.1.1,z.2.2.1))
    (by certify_cost) asWordsCode
  exact Formula.save op (Formula.focus
    (h := fun z : (Terrain × Label) × Words => (z.1.1.2.2,z.2)) (by certify_cost) rankedCode)

def queryCode (f : Bool) : Formula Bit (makeColumn f) := by
  cases f
  · exact Formula.focus (h := fun z : Terrain × Request => (z.1.2.1,z.2.1,z.2.2.1))
      (by certify_cost) pointsCode
  exact Formula.focus (h := fun z : Terrain × Request => (z.1.1,z.2.1,z.2.2.2))
    (by certify_cost) pathsCode

def columnCode (f : Bool) : Formula Bit (columnRanks f) := by
  cases f
  · have op := Formula.focus (h := fun z : Terrain × Request => (z.1.1.1.1,z.2.2.1))
      (by certify_cost) asWordsCode
    have pair := Formula.focus (h := fun z : (Terrain × Request) × Words => (z.1.1.1.1.1,z.2))
      (by certify_cost) padPairCode
    exact Formula.save op (Formula.save pair (Formula.focus
      (h := fun z : ((Terrain × Request) × Words) × Long => (z.1.1.1.2.2,z.2))
      (by certify_cost) columnsCode))
  exact Formula.focus (h := fun z : Terrain × Request => (z.1.2.2,z.2.2.2))
    (by certify_cost) columnsCode

end GMP.Near.Contact

namespace GMP.Near.Contact

open GMP.Tour

def Listed (f : Bool) (n m R : ℕ) (a : Array Tree.Row) (l : Label) :=
  l.1 < R ∧ if f then PointsOK n m a l.2.1 else Fits n m l.2.2

def Offered (f : Bool) (n m R : ℕ) (a : Array Tree.Row) (j : Request) :=
  j.1 < R ∧ if f then FitsAll n m j.2.2 else PointsOK n m a j.2.1

def Separated (f rev : Bool) (n : ℕ) (l : Label) (j : Request) :=
  f = false → rev = false → Apart n j.2.1 l.2.2

def direction (f rev : Bool) := if f then false else rev

variable {n m R : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)} {a : Array Tree.Row}
    {z : Terrain} {l : Label} {j : Request} {f rev : Bool}

theorem row_number (f : Bool) (z : Terrain) (l : Label) : (makeRow f (z,l)).1 = l.1 := by
  cases f <;> rfl

theorem column_number (f : Bool) (z : Terrain) (j : Request) :
    (makeColumn f (z,j)).1 = j.1 := by cases f <;> rfl

theorem Context.order_eq (h : Context G s a z.1 z.2.1 z.2.2) : z.1.1.1 = n :=
  congrArg Prod.fst h.original

theorem Context.row_legal (h : Context G s a z.1 z.2.1 z.2.2)
    (ok : Listed f n m R a l) : Legal n R (makeRow f (z,l)) := by
  cases f
  · exact h.paths ok.1 _
  · exact h.points ok.1 ok.2

theorem Context.rank_legal (h : Context G s a z.1 z.2.1 z.2.2)
    (ok : Listed f n m R a l) :
    ∀ t < 4, Bins.axis (rowRanks f (z,l)) t < room n m := by
  have size : z.1.1.1 = n := congrArg Prod.fst h.original
  cases f
  · exact h.limit (x := l.2.2) ok.2
  · change ∀ t < 4, Bins.axis (ranked (z.2.2,edgeWords z.1.1.1 l.2.1)) t < _
    rw [size]
    exact h.limit (PointsOK.words ok.2)

theorem Context.legal (h : Context G s a z.1 z.2.1 z.2.2)
    (ok : Offered f n m R a j) : Legal n R (makeColumn f (z,j)) := by
  cases f
  · exact h.points ok.1 ok.2
  · exact h.paths ok.1 _

theorem Context.exact (h : Context G s a z.1 z.2.1 z.2.2)
    (row : Listed f n m R a l) (col : Offered f n m R a j)
    (apart : Separated f rev n l j) :
    alpha f z.2.1 (makeRow f (z,l)) (makeColumn f (z,j)) =
      Cluster.flag (Short.rawBit (direction f rev) (rowRanks f (z,l))
        (columnRanks f (z,j)) = true) := by
  have size : z.1.1.1 = n := congrArg Prod.fst h.original
  cases f
  · simp only [makeRow,makeColumn,rowRanks,columnRanks,direction,Bool.false_eq_true,ite_false,size]
    exact h.backward col.2 row.2 (apart rfl) l.1 j.1
  simp only [makeRow,makeColumn,rowRanks,columnRanks,direction,ite_true,size]
  exact h.forward row.2 col.2 l.1 j.1

end GMP.Near.Contact
