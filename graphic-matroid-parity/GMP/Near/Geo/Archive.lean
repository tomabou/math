import GMP.Near.Geo.Locate

/-!
# Physical list addresses in a reserved sparse table

The first cell of a row is the head pointer. All other cells in
that row hold predecessor pointers, indexed by insertion number.
Zero stands for the empty list. The lists in this file are proof
objects and are not traversed when new elements arrive.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro GMP.Queries.Digit

namespace Dim

def rows (v : Dim) := (v.h+1)*v.space*v.lists*v.width
def row (v : Dim) (u : Block) (t b : ℕ) :=
  ((u.1*v.space+u.2)*v.lists+t)*v.width+b
def capacity (v : Dim) := v.rows*(v.space+1)
def cell (v : Dim) (w b : ℕ) := w*(v.space+1)+b

variable {v : Dim} {u r : Block} {n w t b q y i z : ℕ}

theorem second_lt (small : n ≤ v.space) (c : Block.complete v.h n u) :
    u.2 < v.space :=
  c.2.trans_le ((Nat.div_le_self n _).trans small)

theorem row_lt (small : n ≤ v.space) (c : Block.complete v.h n u)
    (ht : t < v.lists) (hb : b < v.width) :
    row v u t b < v.rows :=
  Guide.code_lt hb (Guide.code_lt ht (Guide.code_lt (second_lt small c)
    (Nat.lt_succ_of_le c.1)))

theorem row_eq (small : n ≤ v.space) (c : Block.complete v.h n u)
    (d : Block.complete v.h n r) (ht : t < v.lists) (hb : b < v.width)
    (hq : q < v.lists) (hy : y < v.width) :
    row v u t b = row v r q y → u = r ∧ t = q ∧ b = y := by
  intro eq
  unfold row at eq
  have head := congrArg (· / v.width) eq
  have last := congrArg (· % v.width) eq
  simp only [Guide.code_div _ hb,Guide.code_div _ hy] at head
  simp only [Guide.code_mod _ hb,Guide.code_mod _ hy] at last
  have top := congrArg (· / v.lists) head
  have test := congrArg (· % v.lists) head
  simp only [Guide.code_div _ ht,Guide.code_div _ hq] at top
  simp only [Guide.code_mod _ ht,Guide.code_mod _ hq] at test
  have a := congrArg (· / v.space) top
  have e := congrArg (· % v.space) top
  simp only [Guide.code_div _ (second_lt small c),Guide.code_div _ (second_lt small d)] at a
  simp only [Guide.code_mod _ (second_lt small c),Guide.code_mod _ (second_lt small d)] at e
  exact ⟨Prod.ext a e,test,last⟩

theorem cell_lt (hw : w < v.rows) (hi : i ≤ v.space) :
    cell v w i < v.capacity :=
  Guide.code_lt (Nat.lt_succ_of_le hi) hw

theorem cross (ne : w ≠ z) (hi : i ≤ v.space) (ht : t ≤ v.space) :
    cell v w i ≠ cell v z t := by
  intro eq
  have a := congrArg (· / (v.space+1)) eq
  simp only [cell,Guide.code_div _ (Nat.lt_succ_of_le hi),Guide.code_div _ (Nat.lt_succ_of_le ht)] at a
  exact ne a

theorem apart (ne : i ≠ t) : cell v w i ≠ cell v w t :=
  fun eq => ne (Nat.add_left_cancel eq)

end Dim

abbrev Book := ℕ → List ℕ
namespace Book

def top : List ℕ → ℕ
  | [] => 0
  | i::_ => i+1

def links (v : Dim) (p : Sparse) (w : ℕ) : List ℕ → Prop
  | [] => True
  | i::t => read (p,v.cell w (i+1)) = top t ∧ links v p w t

variable {v : Dim} {p q : Sparse} {w : ℕ} {t : List ℕ}

theorem transfer (h : links v p w t) (same : ∀ j ∈ t,
    read (q,v.cell w (j+1)) = read (p,v.cell w (j+1))) : links v q w t := by
  induction t with
  | nil => exact trivial
  | cons j t ih =>
    rw [links] at h ⊢
    exact ⟨(same j List.mem_cons_self).trans h.1,
      ih h.2 (fun i hi => same i (List.mem_cons_of_mem _ hi))⟩

end Book

structure Linked (v : Dim) (p : Sparse) (L : Book) : Prop where
  capacity : p.size = v.capacity
  head : ∀ w < v.rows, read (p,v.cell w 0) = Book.top (L w)
  prev : ∀ w < v.rows, Book.links v p w (L w)
  low : ∀ w < v.rows, ∀ j ∈ L w, j < v.space

end GMP.Near.Geo

/-!
# Pushing and removing one item from a single row
-/

namespace GMP.Near.Geo

open GMP.Cost

namespace Book

def enter (L : Book) (w j : ℕ) := Function.update L w (j::L w)
def omitHead (L : Book) (w : ℕ) := Function.update L w (L w).tail

variable {v : Dim} {p : Sparse} {w j a : ℕ} {L : Book}

@[simp] theorem entered (L : Book) (w j : ℕ) : enter L w j w = j::L w :=
  Function.update_self _ _ _

@[simp] theorem omitted (L : Book) (w : ℕ) : omitHead L w w = (L w).tail :=
  Function.update_self _ _ _

theorem entryAway (ne : a ≠ w) : enter L w j a = L a :=
  Function.update_of_ne ne _ _

theorem omitAway (ne : a ≠ w) : omitHead L w a = L a :=
  Function.update_of_ne ne _ _

def insert (v : Dim) (w j : ℕ) (p : Sparse) :=
  let q := put p (v.cell w (j+1)) (read (p,v.cell w 0))
  put q (v.cell w 0) (j+1)

def remove (v : Dim) (w j : ℕ) (p : Sparse) :=
  put p (v.cell w 0) (read (p,v.cell w (j+1)))

theorem insert_out (p : Sparse) {i : ℕ} (low : j < v.space) (small : i ≤ v.space)
    (ne : a ≠ w ∨ i ≠ j+1 ∧ i ≠ 0) :
    read (insert v w j p,v.cell a i) = read (p,v.cell a i) := by
  have x : v.cell w 0 ≠ v.cell a i := by
    rcases ne with h|⟨_,h⟩
    · exact Dim.cross h.symm (Nat.zero_le _) small
    by_cases eq : a = w
    · subst a; exact Dim.apart h.symm
    exact Dim.cross (Ne.symm eq) (Nat.zero_le _) small
  have y : v.cell w (j+1) ≠ v.cell a i := by
    rcases ne with h|⟨h,_⟩
    · exact Dim.cross h.symm low small
    by_cases eq : a = w
    · subst a; exact Dim.apart h.symm
    exact Dim.cross (Ne.symm eq) low small
  rw [insert,outside x,outside y]

theorem push (linked : Linked v p L) (hw : w < v.rows)
    (low : j < v.space) (new : j ∉ L w) :
    Linked v (insert v w j p) (enter L w j) := by
  refine ⟨by simp [insert,linked.capacity],?_,?_,?_⟩
  · intro a ha
    by_cases eq : a = w
    · subst a
      rw [entered,top,insert,put_at]
      rw [put_size,linked.capacity]
      exact Dim.cell_lt hw (Nat.zero_le _)
    rw [entryAway eq,insert_out _ low (Nat.zero_le _) (Or.inl eq)]
    exact linked.head a ha
  · intro a ha
    by_cases eq : a = w
    · subst a
      rw [entered,links]
      refine ⟨?_,transfer (linked.prev w hw) ?_⟩
      · have addr : v.cell w (j+1) < p.size := by
          rw [linked.capacity]
          exact Dim.cell_lt hw low
        rw [insert,outside (Dim.apart (Nat.zero_ne_add_one _)),put_at addr,linked.head w hw]
      intro i hi
      have ne : i ≠ j := by rintro rfl; exact new hi
      exact insert_out _ low (linked.low _ hw _ hi)
        (Or.inr ⟨mt Nat.succ.inj ne,Nat.succ_ne_zero _⟩)
    rw [entryAway eq]
    exact transfer (linked.prev a ha) (fun i hi =>
      insert_out _ low (linked.low a ha i hi) (Or.inl eq))
  intro a ha i hi
  by_cases eq : a = w
  · subst a
    rw [entered,List.mem_cons] at hi
    exact hi.elim (fun eq => eq.symm ▸ low) (linked.low _ ha _)
  rw [entryAway eq] at hi
  exact linked.low a ha i hi

end Book
end GMP.Near.Geo

namespace GMP.Near.Geo.Book

open GMP.Cost

variable {v : Dim} {p : Sparse} {w j a : ℕ} {L : Book} {t : List ℕ}

theorem pop (linked : Linked v p L) (hw : w < v.rows)
    (hit : L w = j::t) :
    Linked v (remove v w j p) (omitHead L w) := by
  have prev := linked.prev w hw
  rw [hit,links] at prev
  have away {z : ℕ} (hz : z < v.rows) (ne : z ≠ w) :
      ∀ i ∈ L z, read (remove v w j p,v.cell z (i+1)) = read (p,v.cell z (i+1)) :=
    fun i hi => outside (Dim.cross ne.symm (Nat.zero_le _) (linked.low z hz i hi)) _
  refine ⟨by simp [remove,linked.capacity],?_,?_,?_⟩
  · intro a ha
    by_cases eq : a = w
    · subst a
      rw [omitted,hit,List.tail_cons,remove,put_at,prev.1]
      rw [linked.capacity]
      exact Dim.cell_lt hw (Nat.zero_le _)
    rw [omitAway eq,remove,outside (Dim.cross (Ne.symm eq) (Nat.zero_le _) (Nat.zero_le _))]
    exact linked.head _ ha
  · intro a ha
    by_cases eq : a = w
    · subst a
      rw [omitted,hit,List.tail_cons]
      exact transfer prev.2 (fun _ _ => outside (Dim.apart (Nat.zero_ne_add_one _)) _)
    rw [omitAway eq]
    exact transfer (linked.prev _ ha) (away ha eq)
  intro a ha i hi
  apply linked.low a ha i
  by_cases eq : a = w
  · subst a
    rw [omitted,hit,List.tail_cons] at hi
    rw [hit]
    exact List.mem_cons_of_mem _ hi
  rwa [omitAway eq] at hi

def volume (v : Dim) (L : Book) := ∑ w ∈ Finset.range v.rows, (L w).length

theorem changed {K : Book} (hw : w < v.rows) (same : ∀ a, a ≠ w → K a = L a) :
    volume v K + (L w).length = volume v L + (K w).length := by
  let s := Finset.range v.rows
  have hw' : w ∈ s := Finset.mem_range.mpr hw
  let f := fun x => (K x).length
  let g := fun x => (L x).length
  have eq : (s.erase w).sum f = (s.erase w).sum g := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold f g
    rw [same _ (Finset.mem_erase.mp hi).1]
  change s.sum f + g w = s.sum g + f w
  rw [← s.sum_erase_add f hw',← s.sum_erase_add g hw',eq]
  exact Nat.add_right_comm _ _ _

theorem push_cost (hw : w < v.rows) (j : ℕ) :
    volume v (enter L w j) = volume v L+1 := by
  have eq := changed (K := enter L w j) (L := L) hw (fun _ h => entryAway h)
  rw [entered,List.length_cons] at eq
  omega

theorem pop_cost (hw : w < v.rows) (hit : L w = j::t) :
    volume v (omitHead L w)+1 = volume v L := by
  have eq := changed (K := omitHead L w) (L := L) hw (fun _ h => omitAway h)
  rw [omitted,hit,List.length_cons,List.tail_cons] at eq
  omega

end GMP.Near.Geo.Book

/-!
# Registered products and live witnesses

A registration remains physically present until the observer
reports it stale. The converse requirement covers only witnesses
which are still live. This permits cached cursor advancement.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro

abbrev Registered := Block → ℕ → ℕ → Prop
abbrev Live := Tag → Prop

structure Available (d : Data) (u : Block) (j t : ℕ) : Prop where
  done : Block.complete d.1.h (size d) u
  inside : u.member j
  test : t < d.1.lists

def rowOf (d : Data) (u : Block) (j t : ℕ) :=
  d.1.row u t (location d u t j)

structure Support (d : Data) (R : Registered) (V : Live) (L : Book) : Prop where
  fromRow : ∀ w < d.1.rows, ∀ j ∈ L w, ∃ u t, Available d u j t ∧ R u j t ∧ rowOf d u j t = w
  holds : ∀ u j t, Available d u j t → R u j t → V (tag d j) → j ∈ L (rowOf d u j t)

structure Archive (d : Data) (R : Registered) (V : Live) (p : Sparse) (L : Book) : Prop
    extends Good d, Linked d.1 p L, Support d R V L

variable {d : Data} {u r : Block} {j i t b w : ℕ} {V W : Live}
    {L : Book} {R S : Registered} {p : Sparse}

theorem Available.low (a : Available d u j t) : j < size d := Block.covered a.done a.inside

theorem Available.row (a : Available d u j t) (g : Good d) :
    rowOf d u j t < d.1.rows :=
  Dim.row_lt g.room a.done a.test (location_lt g a.done a.inside)

theorem Available.eq (a : Available d u j t) (g : Good d) (c : Available d r i b)
    (same : rowOf d u j t = rowOf d r i b) :
    u = r ∧ t = b ∧ location d u t j = location d r b i :=
  Dim.row_eq g.room a.done c.done a.test (location_lt g a.done a.inside)
    c.test (location_lt g c.done c.inside) same

theorem Archive.fresh (a : Archive d R V p L) (x : Available d u j t)
    (new : ¬R u j t) : j ∉ L (rowOf d u j t) := by
  intro hit
  obtain ⟨r,b,c,old,eq⟩ := a.fromRow _ (x.row a.toGood) j hit
  obtain ⟨rfl,rfl,_⟩ := c.eq a.toGood x eq
  exact new old

theorem Archive.push (a : Archive d R V p L) (x : Available d u j t)
    (new : ¬R u j t) (eq : ∀ r i b, S r i b ↔ R r i b ∨ (r = u ∧ i = j ∧ b = t)) :
    Archive d S V (Book.insert d.1 (rowOf d u j t) j p) (Book.enter L (rowOf d u j t) j) := by
  have h := Book.push a.toLinked (x.row a.toGood) (x.low.trans_le a.room) (a.fresh x new)
  refine ⟨a.toGood,h,?_,?_⟩
  · intro w hw i hi
    by_cases e : w = rowOf d u j t
    · subst w
      rw [Book.entered,List.mem_cons] at hi
      rcases hi with rfl|hi
      · exact ⟨u,t,x,(eq _ _ _).mpr (Or.inr ⟨rfl,rfl,rfl⟩),rfl⟩
      obtain ⟨r,b,c,old,matchRow⟩ := a.fromRow _ hw i hi
      exact ⟨r,b,c,(eq _ _ _).mpr (Or.inl old),matchRow⟩
    rw [Book.entryAway e] at hi
    obtain ⟨r,b,c,old,matchRow⟩ := a.fromRow w hw i hi
    exact ⟨r,b,c,(eq _ _ _).mpr (Or.inl old),matchRow⟩
  intro r i b c yes live
  rcases (eq _ _ _).mp yes with old|⟨rfl,rfl,rfl⟩
  · have hi := a.holds _ _ _ c old live
    by_cases e : rowOf d r i b = rowOf d u j t
    · rw [e] at hi ⊢
      rw [Book.entered]
      exact List.mem_cons_of_mem _ hi
    rwa [Book.entryAway e]
  rw [Book.entered]
  exact List.mem_cons_self

end GMP.Near.Geo

namespace GMP.Near.Geo

open GMP.Cost

variable {d e : Data} {u r : Block} {j i t b w : ℕ} {V W : Live}
    {L : Book} {R S : Registered} {p : Sparse} {x : Point}

theorem Archive.pop (a : Archive d R V p L) (hw : w < d.1.rows)
    {xs : List ℕ} (hit : L w = j::xs) (stale : ¬V (tag d j)) :
    Archive d R V (Book.remove d.1 w j p) (Book.omitHead L w) := by
  refine ⟨a.toGood,Book.pop a.toLinked hw hit,?_,?_⟩
  · intro z hz i hi
    apply a.fromRow _ hz i
    by_cases eq : z = w
    · subst z
      rw [Book.omitted,hit,List.tail_cons] at hi
      rw [hit]
      exact List.mem_cons_of_mem _ hi
    rwa [Book.omitAway eq] at hi
  intro r i b c old live
  have hi := a.holds _ _ _ c old live
  by_cases eq : rowOf d r i b = w
  · rw [eq,hit,List.mem_cons] at hi
    rw [eq,Book.omitted,hit,List.tail_cons]
    exact hi.resolve_left (fun same => stale (same ▸ live))
  rwa [Book.omitAway eq]

theorem Archive.restrict (a : Archive d R V p L)
    (sub : ∀ j < size d, W (tag d j) → V (tag d j)) : Archive d R W p L :=
  ⟨a.toGood,a.toLinked,a.fromRow,fun _ _ _ c h v => a.holds _ _ _ c h (sub _ c.low v)⟩

theorem Archive.congr (a : Archive d R V p L)
    (eq : ∀ u j t, Available d u j t → (R u j t ↔ S u j t)) : Archive d S V p L := by
  refine ⟨a.toGood,a.toLinked,?_,fun _ _ _ c h => a.holds _ _ _ c ((eq _ _ _ c).mpr h)⟩
  intro w hw j hj
  obtain ⟨u,t,c,h,s⟩ := a.fromRow _ hw j hj
  exact ⟨u,t,c,(eq _ _ _ c).mp h,s⟩

def all : Registered := fun _ _ _ => True

def begun (d : Data) (n h : ℕ) : Registered := fun u _ _ => Block.built d.1.h n h u

theorem Available.extend (a : Available d u j t) (plus : Extension d x e) :
    Available e u j t := by
  refine ⟨?_,a.inside,?_⟩
  · rw [plus.num,plus.same]; exact Block.later a.done
  rw [plus.same]
  exact a.test

theorem Available.row_extend (a : Available d u j t) (plus : Extension d x e) :
    rowOf e u j t = rowOf d u j t := by
  rw [rowOf,plus.toPrior.location_eq a.done a.inside,plus.same]
  rfl

theorem Archive.start (a : Archive d all V p L) (plus : Extension d x e) :
    Archive e (begun e (size d) 0) V p L := by
  refine ⟨plus.toGood,plus.same.symm ▸ a.toLinked,?_,?_⟩
  · intro w hw i hi
    rw [plus.same] at hw
    obtain ⟨u,t,c,_,eq⟩ := a.fromRow _ hw _ hi
    refine ⟨u,t,c.extend plus,?_,(c.row_extend plus).trans eq⟩
    rw [begun,plus.same,Block.built_first]
    exact c.done
  intro u i t c old live
  rw [begun,plus.same,Block.built_first] at old
  have test := c.test
  rw [plus.same] at test
  have was : Available d u i t := ⟨old,c.inside,test⟩
  rw [was.row_extend plus]
  rw [plus.tags i was.low] at live
  exact a.holds _ _ _ was trivial live

theorem Archive.finish (a : Archive d (begun d j (d.1.h+1)) V p L) (eq : size d = j+1) :
    Archive d all V p L := by
  refine a.congr (fun u i t c => ⟨fun _ => trivial,fun _ => ?_⟩)
  rw [begun,Block.built_last,← eq]
  exact c.done

end GMP.Near.Geo
