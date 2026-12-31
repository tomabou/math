import NR53.Branches
import NR53.Tables

/-! Quadratic realization of the hierarchy. The common ancestor test
uses a precomputed cardinality and a witness per nonempty region. -/
set_option autoImplicit false
namespace NR53.Forest
open Phase Finset
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {m n : I → ℕ} {t : I → TreeData} {T : I → ℝ}

theorem count_le (t : TreeData) : count t ≤ t.1 := by
  have b := card_le_univ (readTree 0 t).live
  rwa [live_count,Fintype.card_fin] at b

abbrev Data := ℕ × TreeData × Ids
abbrev Info := Data × Mem ℕ × Mem ℕ

def data (m : ℕ) (t : TreeData) : Data := (m,t,edges t)
def info (m : ℕ) (t : TreeData) : Info := (data m t,sizes m t,sample m t)

theorem member {X : Type} {x : X → Data} {k i : X → ℕ}
    (a : Fixed F x) (b : Fixed F k) (c : Fixed F i) :
    Fixed F (fun j => if k j < (x j).2.2.1 then
      (x j).2.1.2.2.1 ((x j).2.2.2 (k j)) (i j) else true) :=
  Fixed.by_test (b.lt a.snd.snd.fst)
    ((a.snd.fst.snd.snd.fst.get (a.snd.snd.snd.get b)).get c) (.bit true)

theorem paid_info (q : Square n T) (mx : ∀ i, m i < n i) (ex : ∀ i, (t i).1+1 < n i) :
    Paid F (fun i => (m i,t i)) (fun i => info (m i) (t i)) T := by
  let a := fun i => (m i,t i)
  have b := q.budget
  have u := Fixed.var (F := F) (X := ℕ × TreeData)
  have z := Fixed.var (F := F) (X := (ℕ × TreeData) × ℕ)
  have p := Paid.input (F := F) (a := a) (T := T)
  have l (i) : (t i).1 ≤ n i := by have := ex i; omega
  have d : Paid F a (fun i => data (m i) (t i)) T :=
    p.fst.pair (p.snd.pair (u.snd.fst.enumerate
      ((Fixed.num 0).lt (z.fst.snd.snd.snd.snd.get z.snd)) a b (fun i => q.line _ (l i))))
  have v := Fixed.var (F := F) (X := Data)
  have j := Fixed.var (F := F) (X := (Data × ℕ) × ℕ)
  have sel := member j.fst.fst j.fst.snd j.snd
  have lim (i) := q.rect i (show count (t i)+1 ≤ n i by
    have := count_le (t i); have := ex i; omega) (mx i)
  have r := v.snd.snd.fst.inc (.num 1)
  exact d.pair ((d.seq (r.tableSum v.fst sel.ofBool _ b lim)).pair
    (d.seq (r.tableMax v.fst sel (.int 0) _ b lim)))

theorem paid_tree (q : Square n T) (mx : ∀ i, m i < n i) (ex : ∀ i, (t i).1+1 < n i) :
    Paid F (fun i => (m i,t i)) (fun i =>
      (owner (m i) (t i),parent (m i) (t i),above (m i) (t i))) T := by
  have p := paid_info (F := F) q mx ex
  have u := Fixed.var (F := F) (X := Info)
  have j := Fixed.var (F := F) (X := (Info × ℕ) × ℕ)
  have r := u.fst.snd.snd.fst.inc (.num 1)
  have y := j.fst.fst
  have key := (Fixed.int 0).minus (y.snd.fst.get j.snd).asInt
  have sel := member y.fst j.snd j.fst.snd
  have ok := ((y.snd.fst.get j.fst.snd).lt (y.snd.fst.get j.snd)).both
    (member y.fst j.snd (y.snd.snd.get j.fst.snd))
  have l (i) : count (t i)+1 < n i := by
    have := count_le (t i); have := ex i; omega
  have b := q.budget
  have rows := fun i => q.rect i (mx i).le (l i)
  have pairs := fun i => q.rect i (l i).le (l i)
  exact (p.seq (u.fst.fst.tableMax r sel key _ b rows)).pair
    ((p.seq (r.tableMax r ok key _ b pairs)).pair (p.seq (r.tableSum r ok.ofBool _ b pairs)))

theorem paid_graph (q : Square n T) (mx : ∀ i, m i < n i) (ex : ∀ i, (t i).1+1 < n i) :
    Paid F (fun i => (m i,t i)) (fun i => graph (m i) (t i)) T := by
  have p := paid_tree (F := F) q mx ex
  have b := q.budget
  have d := (paid_info (F := F) q mx ex).fst
  have e := d.snd.snd
  have l (i) : count (t i)+1 < n i := by
    have := count_le (t i); have := ex i; omega
  have r := e.fst.thenFixed (Fixed.var.inc (.num 1)) b
  have y := Fixed.var (F := F) (X := Ids × ℕ)
  have f := e.seq (Refine.paid_last Fixed.left (y.fst.snd.get y.snd) _ b
    (fun i => q.line i (show count (t i) ≤ n i from Nat.le_of_succ_le (l i).le)))
  have x := Fixed.var (F := F) (X := (ℕ × Mem ℕ) × ℕ)
  have c := (r.pair p.snd.snd).seq (Fixed.left.payTab (.bit false)
    (((x.fst.snd.get x.snd).rem (.num 2)).eq (.num 1)) _ b (fun i => q.line _ (l i).le))
  let Y := ℕ × TreeData × Mem ℕ × Mem ℕ
  have z := Fixed.var (F := F) (X := (Y × ℕ) × ℕ)
  have g := Fixed.var (F := F) (X := Y)
  have a := z.fst.fst.snd
  have k := a.snd.fst.get z.snd
  have test := ((Fixed.num 0).lt (a.fst.snd.snd.snd.get z.snd)).both
    ((k.eq z.fst.snd).either ((a.snd.snd.get k).eq z.fst.snd))
  have w := (r.pair (d.snd.fst.pair (f.pair p.snd.fst))).seq
    (g.fst.grid g.snd.fst.fst (.bit false) test _ b (fun i => q.grid i (l i).le
      (show (t i).1 ≤ n i by have := ex i; omega)))
  exact r.pair (p.fst.pair (w.pair c))

end NR53.Forest
