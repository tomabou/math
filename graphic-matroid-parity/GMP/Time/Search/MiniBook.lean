import GMP.Time.Search.MiniSplice

/-!
# Binary search on stable scalar slots
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Book := ℕ × Array ℕ

structure Files (k n : ℕ) (v r : Values) (b : Book) : Prop where
  room : n < k
  count : b.2.size = n
  rank : Sorted n v r
  permutation : Represents k b.1 (ranked n r)
  key : ∀ i < n, b.2[i]? = some (v i)

abbrev Enquiry := (Kit × Book) × ℕ × ℕ
abbrev Range := ℕ × ℕ
abbrev Hunt := Enquiry × Range

def compare (w : Enquiry × ℕ) : Run Bool :=
  Cost.bind (selectRank (w.1.1.1,w.1.1.2.1,w.2)) fun q =>
  Cost.bind (Cost.read w.1.1.2.2 q.2.2 0) fun v => Cost.lt v w.1.2.2

def mid (t : Range) :=
  Cost.bind (Cost.add t.1 t.2) fun s => Cost.div s 2

def halve (z : Hunt) : Run Hunt :=
  branch (Cost.lt z.2.1 z.2.2)
    (fun _ =>
      Cost.bind (mid z.2) fun m =>
      branch (compare (z.1,m))
        (fun _ => Cost.bind (Cost.add m 1) fun a => ret (z.1,a,z.2.2))
        (fun _ => ret (z.1,z.2.1,m)))
    (fun _ => ret z)

def locate (z : Hunt) : Run Hunt := Cost.loop z.1.2.1 (fun _ => halve) z

def seek (q : Enquiry) : Run ((Kit × Book) × ℕ) :=
  Cost.bind (Cost.size q.1.2.2) fun n =>
  Cost.bind (locate (q,0,n)) fun w => ret (w.1.1,w.2.1)

theorem book_cell : Cell Bit Book := .pair (.scalar .index) (.ref (.scalar .index))

theorem compare_expr : Expr Bit compare := by certify_cost [selectRank_expr]
theorem mid_expr : Expr Bit mid := by certify_cost
theorem halve_checked : Checked Bit halve := by certify_cost [mid_expr,compare_expr]
theorem locate_checked : Checked Bit locate := by certify_cost [halve_checked]
theorem seek_checked : Checked Bit seek := by certify_cost [locate_checked]

variable {k n h x i : ℕ} {v r : Values} {b : Book} {t : Kit}

theorem compare_spec (g : Kit.Valid k t) (f : Files k n v r b) (h x : ℕ) (hi : i < n) :
    Mini.compare (((t,b),h,x),i) = (decide (v (r i) < x),33) := by
  have q := g.selectRank f.permutation (hi.trans f.room)
  have yes := q.live (hi.trans f.room) ((f.rank.range i hi).trans f.room) ⟨rfl,hi,rfl⟩
  have eq := (q.1 yes).2.2.2.2
  simp only [Mini.compare,Cost.bind,selectRank_cost,Cost.read,← eq,
    f.key _ (f.rank.range i hi),Option.getD_some,Cost.lt]

theorem mid_eq (l u : ℕ) : mid (l,u) = ((l+u)/2,3) := rfl

end GMP.Search.Mini

