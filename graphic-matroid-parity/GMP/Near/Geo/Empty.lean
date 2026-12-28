import GMP.Near.Geo.Commit

/-!
# The dynamic geometric dictionary

A shelf is one owner's append-only history, sorted permutations,
and product lists. The number of unexamined entries is used in the
analysis only. It does not occur in the state of the procedure.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Shelf := Sorted × Sparse

def data (s : Shelf) := s.1.1

def later (v : Dim) (n : ℕ) := pending n (v.h+1)
def workLimit (v : Dim) (n : ℕ) := (v.h+1)*n*v.lists
def enlisted (v : Dim) (n : ℕ) := started n (v.h+1)*v.lists
def growth (v : Dim) (n : ℕ) := fresh n (v.h+1)*v.lists
def toll (v : Dim) (n : ℕ) := fresh n (v.h+1)+1

theorem enlisted_step (v : Dim) (n : ℕ) :
    enlisted v (n+1) = enlisted v n + growth v n := by
  rw [enlisted,enlisted,growth,started_next,Nat.add_mul]

theorem enlisted_le (v : Dim) (n : ℕ) : enlisted v n ≤ workLimit v n :=
  Nat.mul_le_mul_right _ (started_le _ _)

structure Valid (s : Shelf) (V : Live) (r : ℕ) : Prop where
  indexed : Indexed s.1 (size (data s))
  archive : ∃ L, Archive (data s) all V s.2 L ∧ Book.volume (data s).1 L = r
  credit : r ≤ enlisted (data s).1 (size (data s))

variable {s : Shelf} {V W : Live} {r : ℕ}

theorem Valid.good (v : Valid s V r) : Good (data s) := v.indexed.toGood

theorem Valid.bound (v : Valid s V r) : r ≤ workLimit (data s).1 (size (data s)) :=
  v.credit.trans (enlisted_le _ _)

theorem Valid.restrict (v : Valid s V r)
    (le : ∀ j < size (data s), W (tag (data s) j) → V (tag (data s) j)) :
    Valid s W r := by
  obtain ⟨L,m,c⟩ := v.archive
  exact ⟨v.indexed,⟨L,m.restrict le,c⟩,v.credit⟩

def record (v : Point × Shelf) :=
  Cost.bind (evolve (v.1,v.2.1)) fun z => keep z (commit (z,v.2.2))

theorem checkedRecord : Checked Bit (fun v => keep v.1 (record v)) := by
  have pre : Move Bit (fun x : Point × Shelf => (x.2.2,x.1,x.2.1)) := by certify_cost
  have post : Move Bit (fun x : Sparse × Point × Sorted => (x.2.1,x.2.2,x.1)) := by certify_cost
  exact .pipe (.output (.input pre (.frame checkedEvolve)) post) (.frame checkedCommit)

theorem recorded {d : Data} {x : Point} {K : Book} {z : Sorted} {p : Sparse}
    (g : Indexed z (size z.1)) (a : Archive z.1 all V p K)
    (b : Extension d x z.1) (paid : Book.volume z.1.1 K = r+growth d.1 (size d))
    (c : r ≤ enlisted d.1 (size d)) : Valid (z,p) V (r+growth d.1 (size d)) := by
  refine ⟨g,⟨K,a,paid⟩,?_⟩
  change _ ≤ enlisted z.1.1 (size z.1)
  rw [b.num,b.same,enlisted_step]
  exact Nat.add_le_add_right c _

theorem record_spec : ∃ B, Poly Dim.work B ∧
    ∀ (x : Point) s V r, Valid s V r → size (data s) < (data s).1.space →
      let y := record (x,s)
      Extension (data s) x (data y.1) ∧
      Valid y.1 V (r + growth (data s).1 (size (data s))) ∧
      y.2 ≤ B (data s).1*toll (data s).1 (size (data s)) := by
  obtain ⟨A,pa,f⟩ := evolve_spec
  obtain ⟨B,pb,b⟩ := commit_spec
  refine ⟨_,(pa.add pb).plus 1,?_⟩
  intro x s V r old small
  obtain ⟨L,u,v⟩ := old.archive
  obtain ⟨plus,g,cost⟩ := f x s.1 old.indexed small
  let z := (evolve (x,s.1)).1
  obtain ⟨⟨K,a,c⟩,paid⟩ := b z _ V _ L g plus.num (u.start plus)
  have same : z.1.1 = (data s).1 := plus.same
  rw [same,v] at c
  rw [same] at paid
  simp only [record,Cost.bind,keep]
  refine ⟨plus,recorded g a plus (by rw [same]; exact c) old.credit,?_⟩
  change _ ≤ (A (data s).1+B (data s).1+1)*(fresh (size (data s)) ((data s).1.h+1)+1)
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add cost paid) (Nat.succ_pos _)

end GMP.Near.Geo

/-!
# Reserving an empty geometric dictionary

The reservation creates a sparse index via the scalar backing-store
implementation. The append-only arrays start empty.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {X Y : Type} {f w : X → ℕ}

def emptyArrayCode (w : X → ℕ) (sc : Cell Bit Y) :
    Code w (fun _ => (#[] : Array Y)) where
  run _ := Cost.newArray ()
  checked := .input (.save .unit (.lit .unit ())) (.frame (.newArray sc))
  value _ := rfl
  time := Poly.const _ 3

def spareCode (w : X → ℕ) (a : Formula Bit f) :
    Code w (fun x => blank (f x)) where
  run x := Cost.bind (a.run x) Sparse.reserve
  checked := letKeep a.check (.frame Sparse.reserve_checked)
  value x := by rw [Cost.bind_val,a.value]; rfl
  time := by
    obtain ⟨c,h⟩ := a.bounded
    refine (Poly.const _ (c+7)).mono ?_
    intro x
    rw [Cost.bind_cost,Sparse.reserve_cost]
    have := h x
    omega

def empty (v : Dim) : Shelf := (((v,#[],#[]),blank v.slots),blank v.capacity)

def emptyCode : Code Dim.work empty := by
  let base : Code Dim.work id := Code.fixed _ (by fixed_formula)
  let nums := emptyArrayCode Dim.work (.scalar .index)
  let tags := emptyArrayCode Dim.work (Y := Tag)
    (.scalar (.pair .index (.pair .index (.pair .index .index))))
  let d := base.both (nums.both tags)
  let p := spareCode Dim.work (f := Dim.slots) (by fixed_formula)
  let q := spareCode Dim.work (f := Dim.capacity) (by fixed_formula)
  exact (d.both p).both q

def planSize (v : ℕ × ℕ) := v.1+v.2

def planCode : Code planSize (fun v => Dim.plan v.1 v.2) := by
  let k : Code planSize Prod.fst := Code.fixed _ (by fixed_formula)
  let h : Code planSize Prod.snd := Code.fixed _ (by fixed_formula)
  have pk : Poly planSize Prod.fst := (Poly.param _).mono (fun _ => Nat.le_add_right _ _)
  have ph : Poly planSize Prod.snd := (Poly.param _).mono (fun _ => Nat.le_add_left _ _)
  let two := Code.number planSize 2
  let cap := two.pow h ph
  let l := (h.add two).pow k pk
  let b := ((two.mul cap).add two).pow k pk
  exact k.both (h.both (cap.both (l.both b)))

theorem empty_valid {v : Dim} (ok : Dim.Exact v) (V : Live) : Valid (empty v) V 0 := by
  have g : Good (v,#[],#[]) := ⟨ok,Nat.zero_le _,by simp [Geo.size]⟩
  let L : Book := fun _ => []
  have linked : Linked v (blank v.capacity) L :=
    ⟨rfl,fun _ _ => rfl,fun _ _ => trivial,fun _ _ _ h => (List.not_mem_nil h).elim⟩
  refine ⟨⟨g,rfl,?_,le_rfl⟩,⟨L,⟨g,linked,?_,?_⟩,?_⟩,Nat.zero_le _⟩
  · intro u hu _ _ _ hj
    exact (Nat.not_lt_zero _ (Block.covered hu hj)).elim
  · intro _ _ _ h
    exact (List.not_mem_nil h).elim
  · intro _ _ _ c
    exact (Nat.not_lt_zero _ c.low).elim
  simp [Book.volume,L]

end GMP.Near.Geo
