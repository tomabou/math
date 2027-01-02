import NR53.ForestCost

/-! Compute the number of axes and private axes at each site and the
degree of that site. The heavier color is chosen by two scalar sums. -/
set_option autoImplicit false
namespace NR53
section

theorem Fixed.boolean {F X : Type} [Field F] [DecidableEq F] {a b : X → Bool}
    (h : Fixed F a) (g : Fixed F b) : Fixed F (fun x => decide (a x = b x)) :=
  (h.xor g).neg.congr (by intro x; cases a x <;> cases b x <;> rfl)

theorem tail_val {m h : ℕ} (i : Fin (m+h)) : i ∈ tailSet m h ↔ m ≤ i.val := by
  induction i using Fin.addCases with
  | left i => simp [i.isLt]
  | right i => simp

namespace Forest.Graph
open Finset Locations Phase
variable (g : Graph) (m b e : ℕ)

def pop := tab 0 g.1 (fun k =>
  totalN m (fun j => if g.2.1 j = k then 1 else 0))

def tails := tab 0 g.1 (fun k =>
  totalN m (fun j => if (decide (b ≤ j) && decide (g.2.1 j = k)) then 1 else 0))

def degrees := tab 0 g.1 (fun k =>
  totalN e (fun i => if g.2.2.1 k i then 1 else 0))

def eligible (d a z : ℕ) : ℕ :=
  if (decide (d < 3) && decide (a = d) && decide (a < z+2)) then 1 else 0

def value := tab 0 g.1 (fun k => eligible (degrees g e k) (pop g m k) (tails g m b k))

def amount (f : Mem ℕ) (c : Bool) :=
  totalN g.1 (fun k => if g.2.2.2 k = c then f k else 0)
def heavy (f : Mem ℕ) := decide (amount g f false < amount g f true)

def chosen (f : Mem ℕ) := tab false g.1 (fun k =>
  decide (g.2.2.2 k = heavy g f) && decide (0 < f k))

def pick := chosen g (value g m b e)
end Forest.Graph

namespace Forest.Describes
open Finset Phase Locations Graph
variable {b h m : ℕ} {t : TreeData} {G : Locations m t.1 (count t+1)}
    (d : Describes m t G)
theorem graph_size (m t) : (graph m t).1 = count t+1 := rfl
include d

theorem pop_eq (k) : pop (graph m t) m k.val = (G.nodes univ).load k := by
  rw [pop,graph_size,tab_in _ _ k.isLt,totalN]
  change _ = (piece G.site k univ).card
  rw [piece,card_filter]
  simp only [graph,← d.seat,Fin.val_inj]

theorem degree_eq (k) : degrees (graph m t) t.1 k.val = (G.nodes univ).deg k := by
  rw [degrees,graph_size,tab_in _ _ k.isLt,totalN]
  change (∑ i : Fin t.1, if incident m t k.val i.val then 1 else 0) = (G.star k).card
  simp only [d.branch,← sum_filter]
  simp

theorem chosen_iff {f : Mem ℕ} {u : Fin (count t+1) → ℕ}
    (hu : ∀ k, f k.val = u k) (k : Fin (count t+1)) :
    chosen (graph m t) f k.val ↔ k ∈ (G.nodes univ).group u := by
  rw [chosen,graph_size,tab_in _ _ k.isLt,Sites.in_group]
  simp only [graph,heavy,amount,totalN,nodes,Sites.heavy,Sites.weight,
    Bool.and_eq_true,decide_eq_true_eq,d.tint,hu]
  rfl

omit d in
theorem tails_eq {G : Locations (b+h) t.1 (count t+1)} (d : Describes (b+h) t G) (k) :
    tails (graph (b+h) t) (b+h) b k.val = (G.nodes (tailSet b h)).load k := by
  rw [tails,graph_size,tab_in _ _ k.isLt,totalN]
  change _ = (piece G.site k (tailSet b h)).card
  rw [piece,card_filter,← sum_filter]
  simp only [graph,← d.seat,Fin.val_inj,Bool.and_eq_true,decide_eq_true_eq]
  rw [← sum_filter]
  congr 1
  ext i; simp [tail_val]

omit d in
theorem pick_iff {G : Locations (b+h) t.1 (count t+1)} (d : Describes (b+h) t G) (k) :
    pick (graph (b+h) t) (b+h) b t.1 k.val ↔ k ∈ Cleared.pick G (tailSet b h) := by
  unfold Graph.pick Cleared.pick
  apply d.chosen_iff
  intro i
  rw [Graph.value,graph_size,tab_in _ _ i.isLt,d.degree_eq,d.pop_eq,d.tails_eq,Graph.eligible,Sites.eligible]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> omega

end Forest.Describes

end

/-! Scalar implementation of the two-color selection. -/
section

theorem Fixed.leN {F X : Type} [Field F] [DecidableEq F] {a b : X → ℕ}
    (h : Fixed F a) (g : Fixed F b) : Fixed F (fun x => decide (a x ≤ b x)) :=
  (h.lt (g.inc (.num 1))).congr (by intro x; simp)

namespace Forest.Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {m b n e : I → ℕ} {g : I → Graph} {f : I → Mem ℕ} {T : I → ℝ}

theorem paid_chosen (q : Square n T) (v : ∀ i, (g i).1 < n i) :
    Paid F (fun i => (g i,f i)) (fun i => chosen (g i) (f i)) T := by
  let a := fun i => (g i,f i)
  have p := Paid.input (F := F) (a := a) (T := T)
  have h := q.budget
  have l := fun i => q.line i (v i).le
  have u := Fixed.var (F := F) (X := Graph × Mem ℕ)
  have x := Fixed.var (F := F) (X := (Graph × Mem ℕ) × ℕ)
  have w (c : Bool) : Paid F a (fun i => amount (g i) (f i) c) T :=
    u.fst.fst.sumN (Fixed.by_test ((x.fst.fst.snd.snd.snd.get x.snd).boolean (.bit c))
      (x.fst.snd.get x.snd) (.num 0)) a h l
  have j := ((w false).pair (w true)).thenFixed (Fixed.left.lt Fixed.right) h
  have z := Fixed.var (F := F) (X := ((Graph × Mem ℕ) × Bool) × ℕ)
  have y := z.fst.fst
  have sel := ((y.fst.snd.snd.snd.get z.snd).boolean z.fst.snd).both
    ((Fixed.num 0).lt (y.snd.get z.snd))
  exact (p.pair j).seq ((Fixed.left.seq u.fst.fst).payTab (.bit false) sel _ h l)

abbrev Counts := ℕ × Mem ℕ × Mem ℕ × Mem ℕ
abbrev Population := Graph × ℕ × ℕ × ℕ

theorem paid_pick (q : Square n T) (v : ∀ i, (g i).1 < n i)
    (mx : ∀ i, m i < n i) (ex : ∀ i, e i < n i) :
    Paid F (fun i => (g i,m i,b i,e i)) (fun i => pick (g i) (m i) (b i) (e i)) T := by
  let a := fun i => (g i,m i,b i,e i)
  have h := q.budget
  have p := Paid.input (F := F) (a := a) (T := T)
  have u := Fixed.var (F := F) (X := Population)
  have x := Fixed.var (F := F) (X := (Population × ℕ) × ℕ)
  have z := x.fst.fst
  have loc := (z.fst.snd.fst.get x.snd).eq x.fst.snd
  have tail := (z.snd.snd.fst.leN x.snd).both loc
  have edge := (z.fst.snd.snd.fst.get x.fst.snd).get x.snd
  have l := fun i => q.rect i (v i).le (mx i)
  have s := u.fst.fst.tableSum u.snd.fst (Fixed.by_test loc (.num 1) (.num 0)) a h l
  have t := u.fst.fst.tableSum u.snd.fst tail.ofBool a h l
  have d := u.fst.fst.tableSum u.snd.snd.snd edge.ofBool a h
    (fun i => q.rect i (v i).le (ex i))
  have j := Fixed.var (F := F) (X := Counts × ℕ)
  have y := j.fst.snd
  have deg := y.fst.get j.snd
  have rows := y.snd.fst.get j.snd
  have extra := y.snd.snd.get j.snd
  have sel := (((deg.lt (.num 3)).both (rows.eq deg)).both
    (rows.lt (extra.inc (.num 2)))).ofBool
  have scores : Paid F a (fun i => value (g i) (m i) (b i) (e i)) T :=
    (p.fst.fst.pair (d.pair (s.pair t))).seq (Fixed.left.payTab (.num 0) sel _ h
      (fun i => q.line i (v i).le))
  exact (p.fst.pair scores).seq (paid_chosen q v)

end Forest.Graph

end

end NR53
