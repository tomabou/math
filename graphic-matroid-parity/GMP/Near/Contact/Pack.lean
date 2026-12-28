import GMP.Near.Contact.Match
import GMP.Near.Fixed.Tables
import GMP.Near.Engine.Supply

/-!
# Reading the actual source labels

The two linear passes use identical row numbers. The original
terrain and labels are retained for later probes and updates.
-/

namespace GMP.Near.Contact

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Labels := Array Label
abbrev Table := Terrain × Labels
abbrev Lists := Array (Row 4) × Array Radix.Key

def label (l : Labels) (i : ℕ) := l[i]?.getD (0,(0,0),(0,0),0,0)
def atLabel (z : Table × ℕ) := (z.1.1,label z.1.2 z.2)

def countCode : Formula Bit (fun z : Table => z.2.size) := by fixed_formula
def labelCode : Formula Bit (fun z : Table × ℕ => label z.1.2 z.2) := by fixed_formula

def atRow (f : Bool) : Formula Bit (fun z : Table × ℕ => makeRow f (atLabel z)) :=
  labelCode.save (Formula.focus (h := fun z : (Table × ℕ) × Label => (z.1.1.1,z.2))
    (by certify_cost) (rowCode f))

def atRank (f : Bool) : Formula Bit (fun z : Table × ℕ => rowRanks f (atLabel z)) :=
  labelCode.save (Formula.focus (h := fun z : (Table × ℕ) × Label => (z.1.1.1,z.2))
    (by certify_cost) (rankCode f))

def generate (f : Bool) : Table → Run Lists :=
  Fixed.both (table countCode (atRow f) (Near.blank 4)) (table countCode (atRank f) (0,0,0,0))

theorem checkedGenerate (f : Bool) :
    Checked Bit (fun z => Reduction.ArrayCode.keep z (generate f z)) :=
  checkedBoth (checkedTable _ _ _) (checkedTable _ _ _)

def Generated (f : Bool) (z : Table) (r : Lists) :=
  Exact z.2.size (fun i => makeRow f (atLabel (z,i))) r.1 ∧
  Exact z.2.size (fun i => rowRanks f (atLabel (z,i))) r.2

theorem generate_spec (f : Bool) : ∃ C, ∀ z : Table,
    Generated f z (generate f z).1 ∧ (generate f z).2 ≤ C*(z.2.size+1) :=
  both_spec
    (P := fun z : Table => Exact z.2.size (fun i => makeRow f (atLabel (z,i))))
    (Q := fun z : Table => Exact z.2.size (fun i => rowRanks f (atLabel (z,i))))
    (n := fun z : Table => z.2.size)
    (table_spec countCode (atRow f) (Near.blank 4)) (table_spec countCode (atRank f) (0,0,0,0))

end GMP.Near.Contact

/-!
# Passing the prepared store to a search engine

The returned residue consists of the original graph, the retained
DFS nodes, the permanent tour ranks and the application labels. The
cluster store itself is moved into the near-engine source.
-/

namespace GMP.Near.Contact

open GMP.Cost GMP.Queries.Digit
open GMP.Near.Aggregate (Axes)

abbrev Setup := ℕ × ℕ × Table
abbrev Residue := Base × Tour.Points × Labels
abbrev Output := Residue × Source 4 × Axes

def size (z : Setup) := z.2.2.1.1.1.1
def width (z : Setup) := z.2.2.1.2.2.size
def rest (z : Setup) : Residue := (z.2.2.1.1,z.2.2.1.2.2,z.2.2.2)

def arrange (z : Setup) (t : Scale.Values) (L : ℕ) (r : Lists) : Output :=
  (rest z,((size z,z.1,t.1,t.2.1),z.2.2.1.2.1,r.1),r.2,L,t.2.2.1)

def build (f : Bool) (z : Setup) :=
  Cost.bind (Scale.compute (size z,z.2.1)) fun t =>
  Cost.bind (Cost.size z.2.2.1.2.2) fun L =>
  let w := generate f z.2.2
  (arrange z t L w.1,w.2)

theorem checkedBuild (f : Bool) : Checked Bit (build f) := by
  have first : Move Bit (fun z : Setup => (z,size z,z.2.1)) := by
    unfold size
    certify_cost
  have calcCode : Checked Bit Scale.compute := .output Scale.checkedCompute .snd
  have prep : Checked Bit (fun z : Setup => Reduction.ArrayCode.keep z
      (Scale.compute (size z,z.2.1))) :=
    .input first (.frame calcCode)
  have work : Checked Bit (fun v : (Setup × Scale.Values) × ℕ =>
      let w := generate f v.1.1.2.2
      (arrange v.1.1 v.1.2 v.2 w.1,w.2)) := by
    have pre : Move Bit (fun v : (Setup × Scale.Values) × ℕ =>
        ((v.1.1.1,v.1.1.2.1,v.1.2,v.2),v.1.1.2.2)) := by certify_cost
    have post : Move Bit (fun v : (ℕ × ℕ × Scale.Values × ℕ) × Table × Lists =>
        arrange (v.1.1,v.1.2.1,v.2.1) v.1.2.2.1 v.1.2.2.2 v.2.2) := by
      unfold arrange rest size
      certify_cost
    exact .output (.input pre (.frame (checkedGenerate f))) post
  have read : Expr Bit (fun v : Setup × Scale.Values => Cost.size v.1.2.2.1.2.2) :=
    .size (by certify_cost)
  exact .pipe prep (.bind read work)

def loaded (z : Setup) (r : Lists) :=
  arrange z (Scale.jump (size z),Scale.period (size z) z.2.1,z.2.1^20,Scale.chip (size z))
    (width z) r

theorem build_spec (f : Bool) : ∃ C, ∀ z : Setup,
    Generated f z.2.2 (generate f z.2.2).1 ∧
    (build f z).1 = loaded z (generate f z.2.2).1 ∧
    (build f z).2 ≤ C*(size z+z.2.2.2.size+1) := by
  obtain ⟨A,h⟩ := generate_spec f
  refine ⟨A+724,?_⟩
  intro z
  obtain ⟨eq,price⟩ := Scale.compute_spec (size z) z.2.1
  obtain ⟨built,time⟩ := h z.2.2
  refine ⟨built,?_,?_⟩
  · simp only [build,Cost.bind,eq,Cost.size,loaded,width]
  have le := Outer.width_le (size z)
  simp only [build,Cost.bind,Cost.size]
  rw [Nat.add_mul]
  have base : A*(z.2.2.2.size+1) ≤ A*(size z+z.2.2.2.size+1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end GMP.Near.Contact

namespace GMP.Near.Contact

open GMP.Near.Aggregate (Axes)
open GMP.Tour

variable {n m R b i : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {a : Array Tree.Row} {z : Terrain} {l : Labels} {f rev : Bool} {y : Lists}
    {w : Source 4} {r : Axes} {j : Request}

structure Placed (f : Bool) (G : Instance (Fin n) (Fin m)) (s : Finset (Fin m))
    (a : Array Tree.Row) (z : Terrain) (l : Labels) (w : Source 4) (r : Axes) : Prop where
  location : Context G s a z.1 z.2.1 z.2.2
  count : w.1.1 = n
  cluster : w.2.1 = z.2.1
  range : r.2.1 = room n m
  indices : ∀ i < l.size, Listed f n m w.1.2.1 a (label l i)
  size : w.2.2.size = l.size
  tokens : r.1.size = l.size
  number : ∀ i < l.size, row w i = makeRow f (z,label l i)
  values : ∀ i < l.size, Short.pos r.1 i = rowRanks f (z,label l i)

theorem placed (h : Context G s a z.1 z.2.1 z.2.2) (enough : z.2.2.size = room n m)
    (indices : ∀ i < l.size, Listed f n m R a (label l i))
    (ok : Generated f (z,l) y) (b : ℕ) :
    let out := loaded (R,b,z,l) y
    Placed f G s a z l out.2.1 out.2.2 := by
  refine ⟨h,h.order_eq,rfl,enough,indices,ok.1.size,ok.2.size,?_,?_⟩
  · intro i hi
    change y.1[i]?.getD _ = _
    rw [ok.1.cell i hi]
    rfl
  intro i hi
  change y.2[i]?.getD _ = _
  rw [ok.2.cell i hi]
  rfl

theorem Placed.ready (h : Placed f G s a z l w r) (params : Scale.Parameters w b) :
    Near.Ready w := by
  refine ⟨⟨a,?_⟩,?_,?_,?_,?_⟩
  · rw [h.count,h.cluster]
    exact h.location.ready
  · rw [params.base]
    exact Scale.jump_two _
  · rw [params.base]
    exact Scale.fits _
  · rw [params.stride]
    exact Scale.period_pos _ params.positive
  intro i hi
  have data := h.indices i (hi.trans_eq h.size)
  rw [h.number _ (hi.trans_eq h.size),h.count]
  exact h.location.row_legal data

theorem Placed.admissible (h : Placed f G s a z l w r) (pos : 0 < r.2.2) :
    Aggregate.Admissible w r := by
  refine ⟨pos,h.tokens.trans h.size.symm,?_⟩
  intro i hi
  have lt := hi.trans_eq h.tokens
  change ∀ t < 4, Bins.axis (Short.pos r.1 i) t < _
  rw [h.values _ lt,h.range]
  exact h.location.rank_legal (h.indices i lt)

theorem Placed.rectangle (h : Placed f G s a z l w r) (hi : i < l.size) :
    (row w i).1 = (label l i).1 := by
  rw [h.number i hi,row_number]

theorem Placed.response (h : Placed f G s a z l w r) (ok : Offered f n m w.1.2.1 a j)
    (apart : ∀ i < l.size, (label l i).1 = j.1 → Separated f rev n (label l i) j) :
    Near.Legal w.1.1 w.1.2.1 (makeColumn f (z,j)) ∧
      Short.Exact f w (makeColumn f (z,j)) r.1 (direction f rev) (columnRanks f (z,j)) := by
  refine ⟨h.count.symm ▸ h.location.legal ok,⟨?_⟩⟩
  intro i hi same
  have lt := hi.trans_eq h.size
  rw [h.rectangle lt,column_number] at same
  rw [h.cluster,h.number _ lt,h.values _ lt]
  exact h.location.exact (h.indices i lt) ok (apart i lt same)

end GMP.Near.Contact

/-!
# The reduced order and the rank limit

The permanent tour needs only a polynomial universe after the
linear reduction. The same constants cover the direct digit
representation and the setup charge of the ordinary lists.
-/

namespace GMP.Near.Contact

open GMP.Tour

variable {n m R b i c d ℓ K C : ℕ}
    {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {a : Array Tree.Row} {z : Terrain} {l : Labels} {f : Bool} {y : Lists}

theorem polynomial (hn : 0 < n) (hm : m ≤ n^4) (hc : 17 ≤ c) : room n m ≤ (2*n)^c := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < 2*n) (by omega : 4 ≤ c))
  have := Nat.le_self_pow (by decide : 4 ≠ 0) n
  rw [room_eq,mul_pow]
  omega

theorem linear (hn : 0 < n) (hm : n ≤ 4*m) (hc : 17 ≤ c) :
    room n m ≤ c*m*Time.width n := by
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Time.width_pos hn))
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
  rw [room_eq]
  omega

structure Scope (n m R M ℓ K C c d : ℕ) : Prop where
  positive : 0 < n
  linear : n ≤ 4*m
  polynomial : m ≤ n^4
  factor : 17 ≤ c
  low : Time.scale n Time.cutoff ≤ (ℓ : ℝ)
  high : (ℓ : ℝ) ≤ Real.sqrt n
  rectangles : R+1 ≤ c*ℓ*Time.size n ℓ^41
  labels : M ≤ c*m
  cuts : K ≤ c*Time.size n ℓ
  extra : C ≤ c*Time.levels n ℓ^d

def batch (w : Output) (ℓ K C : ℕ) : Engine.Batch 4 :=
  ⟨w.2.1,w.2.2,ℓ,K,C⟩

theorem parameters (h : Context G s a z.1 z.2.1 z.2.2) (enough : z.2.2.size = room n m)
    (indices : ∀ i < l.size, Listed f n m R a (label l i))
    (ok : Generated f (z,l) y) (scope : Scope n m R l.size ℓ K C c d) :
    let w := loaded (R,Time.size n ℓ,z,l) y
    let x := batch w ℓ K C
    Placed f G s a z l x.s x.r ∧ Engine.Fits x c d ∧ Scale.Size x.s x.r m ℓ c := by
  let x := batch (loaded (R,Time.size n ℓ,z,l) y) ℓ K C
  have pl : Placed f G s a z l x.s x.r := placed h enough indices ok _
  have nx : x.n = n := pl.count
  have bx : x.b = Time.size n ℓ := congrArg (fun i => Time.size i ℓ) nx
  have parts : x.r.2.2 = x.b^20 := congrArg (· ^ 20) bx.symm
  have params : Scale.Parameters x.s x.b := ⟨x.pos,rfl,by rw [bx]; rfl⟩
  refine ⟨pl,⟨pl.ready params,pl.admissible (parts.symm ▸ pow_pos x.pos _),params,
    nx.symm ▸ scope.positive,parts,?_,?_,?_⟩,?_⟩
  · change x.r.2.1 ≤ (2*x.n)^c
    rw [pl.range,nx]
    exact polynomial scope.positive scope.polynomial scope.factor
  · change K ≤ c*x.b
    rw [bx]
    exact scope.cuts
  · change C ≤ c*Time.levels x.n ℓ^d
    rw [nx]
    exact scope.extra
  change Scale.Size x.s x.r m ℓ c
  constructor
  · rw [pl.count]; exact scope.positive
  · rw [pl.count]; exact scope.linear
  · rw [pl.count]; exact scope.low
  · rw [pl.count]; exact scope.high
  · rw [pl.count]; exact scope.rectangles
  · rw [pl.size]; exact scope.labels
  · rw [pl.range,pl.count]
    exact linear scope.positive scope.linear scope.factor

end GMP.Near.Contact

namespace GMP.Near.Contact

open GMP.Tour

theorem bounds (f : Bool) (c : ℕ) :
    ∃ A, ∀ {n m : ℕ} {G : Instance (Fin n) (Fin m)}
      {s : Finset (Fin m)} {a : Array Tree.Row} {z : Terrain}
      {l : Labels} {R ℓ K C d : ℕ},
      Context G s a z.1 z.2.1 z.2.2 → z.2.2.size = room n m →
      (∀ i < l.size, Listed f n m R a (label l i)) →
      Scope n m R l.size ℓ K C c d →
      let y := build f (R,Time.size n ℓ,z,l)
      let x := batch y.1 ℓ K C
      y.1.1 = (z.1,z.2.2,l) ∧ Placed f G s a z l x.s x.r ∧
        Engine.Fits x c d ∧ Scale.Size x.s x.r m ℓ c ∧ y.2 ≤ A*m := by
  obtain ⟨B,run⟩ := build_spec f
  refine ⟨B*(c+5),?_⟩
  intro n m G s a z l R ℓ K C d h sz labels scope
  obtain ⟨made,eq,cost⟩ := run (R,Time.size n ℓ,z,l)
  obtain ⟨pl,fits,size⟩ := parameters h sz labels made scope
  dsimp only
  rw [eq]
  refine ⟨rfl,pl,fits,size,cost.trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have := scope.labels
  have := scope.positive
  have := scope.linear
  change z.1.1.1+l.size+1 ≤ _
  rw [h.order_eq,Nat.add_mul]
  omega

end GMP.Near.Contact
