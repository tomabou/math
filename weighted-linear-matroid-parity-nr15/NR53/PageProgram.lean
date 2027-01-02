import NR53.PageLines
import NR53.PackBoard
import NR53.PageMask
import NR53.PackDeckCost
import NR53.PackSlotCost
import NR53.PageBlock
import NR53.PageBase

/-! Linear construction of both lists, their inverse maps and incoming probe addresses. Reading the two lists by color incurs one scalar branch. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {X : Type} {l t : X → Ids} {p : X → Board} {i : X → ℕ}

section
variable (a : I → Board) (b : Budget T) (m : ∀ i, ((a i).n:ℝ) ≤ T i)

include b m
theorem pay_first (h : Bool) : Paid F a (fun i => (a i).first h) T := by
  have z := Fixed.var (F:=F) (X:=Board)
  have v := Fixed.var (F:=F) (X:=Board × ℕ)
  have u := v.fst.fst.snd.get v.snd
  have l := (u.fst.eq v.fst.fst.fst.snd).both (fixed_at v.fst v.snd).neg
  have k := u.snd.fst.both ((fixed_actual v.fst v.snd).both l).neg
  exact z.fst.fst.fst.enumerate (k.both (fixed_eq u.snd.snd h)) _ b m

theorem pay_line (h : Bool) : Paid F a (fun i => (a i).line h) T :=
  pay_cat (pay_first a b m h) (pay_slice a b m true h) b fun i =>
    (Nat.cast_le.mpr ((a i).listed_line h).le).trans (m i)

theorem pay_old (h : Bool) (u : ∀ i, (((a i).n+2:ℕ):ℝ) ≤ T i) :
    Paid F a (fun i => (a i).oldAt h) T := by
  have z := Fixed.var (F:=F) (X:=Board × Ids)
  have v := Fixed.var (F:=F) (X:=(Board × Ids) × ℕ)
  have k := (v.snd.lt (.num 2)).by_test v.fst.fst.fst.fst.fst
    (v.fst.snd.snd.get (v.snd.dec (.num 2)))
  exact (Paid.input.pair (pay_line a b m h)).seq
    ((z.fst.fst.fst.fst.inc (.num 2)).payTab z.fst.fst.fst.fst k _ b u)

theorem pay_ids : Paid F a (fun i => (a i).ids) T := by
  have u (h : Bool) := pay_back (pay_line (F:=F) a b m h) b fun i =>
    (Nat.cast_le.mpr ((a i).listed_line h).le).trans (m i)
  let Y := Board × Mem ℕ × Mem ℕ
  have z := Fixed.var (F:=F) (X:=Y)
  have v := Fixed.var (F:=F) (X:=Y × ℕ)
  have r := (v.fst.fst.fst.snd.get v.snd).snd.snd
  have w := (Fixed.num 2).inc ((r.branch v.fst.snd.fst v.fst.snd.snd).get v.snd)
  have j := (Paid.input.pair ((u true).pair (u false))).seq
    (z.fst.fst.fst.fst.payTab (.num 0) w _ b m)
  apply j.congr
  intro i
  change tab 0 (a i).n (fun s => 2 +
    (if (a i).row s then back ((a i).line true) else back ((a i).line false)) s) =
      tab 0 (a i).n (a i).indexAt
  congr 1
  funext s
  unfold Board.indexAt
  cases (a i).row s <;> rfl

end

/-! Writing both orientation flags, the gate entries and output selectors takes linear time. -/
section
open Recovery

section
variable (a : I → Board) (b : Budget T) (m : ∀ i, ((a i).n:ℝ) ≤ T i)

theorem write_gate {h : X → Bool} (w : Fixed F h) (j : ℕ) :
    Fixed F (fun x => Board.gate (h x) j) :=
  ((Fixed.bit true).pair (w.pair (.bit false))).pair
    ((Fixed.num 0).pair ((Fixed.int 0).pair ((Fixed.bit false).pair (.num j))))

include b m
theorem pay_switches : Paid F a (fun i => (a i).switches) T := by
  have r := pay_back (pay_shared (F:=F) a b m) b
    (fun i => (Nat.cast_le.mpr (a i).listed_shared.le).trans (m i))
  let Y := Board × Mem ℕ × Mem ℕ
  have z := Fixed.var (F:=F) (X:=Y)
  have v := Fixed.var (F:=F) (X:=Y × ℕ)
  have w := v.fst.fst.fst.snd.get v.snd
  have f := (fixed_busy v.fst.fst v.snd).branch ((Fixed.num 2).pair (v.fst.snd.fst.get v.snd))
    ((Fixed.num 1).pair (v.fst.snd.snd.get w.fst))
  have y := w.snd.fst.branch f ((Fixed.num 0).pair (.num 0))
  exact (Paid.input.pair (r.pair (pay_pureNum a b m))).seq
    (z.fst.fst.fst.fst.payTab ((Fixed.num 0).pair (.num 0)) y _ b m)

theorem pay_booklets (v : I → Mem ℤ) (u : I → Bool) :
    Paid F (fun i => (a i,v i,u i)) (fun i => (a i).booklets (v i) (u i)) T := by
  let Y := Board × Mem ℤ × Bool
  have h := Paid.input (F:=F) (T:=T) (a:=fun i => (a i,v i,u i))
  have w := h.pair (h.fst.seq (pay_ids a b m))
  have z := Fixed.var (F:=F) (X:=Y × Mem ℕ)
  have k := Fixed.var (F:=F) (X:=(Y × Mem ℕ) × ℕ)
  have d := w.seq (pay_deck _ z.fst.fst z.fst.snd.fst (k.fst.snd.get k.snd) b m)
  have r := Fixed.var (F:=F) (X:=Y × Deck)
  have n := r.fst.fst.fst.fst.fst
  have t := r.snd.snd.put n (write_gate r.fst.snd.snd 1)
  have q := t.put (n.inc (.num 1)) (write_gate (.bit false) 0)
  exact (h.pair d).thenFixed ((n.inc (.num 2)).pair q) b

end

/-! The cost envelope charges the two light strips and the ambient linear overhead, with no term for the heavy corner. -/
section
variable {a : I → Board} {g : I → Grid F}

section

def area (x : Board) : ℝ :=
  ((x.n:ℝ)+2) + (x.start true:ℝ)*x.span false + ((x.slice true true).1:ℝ)*x.start false

theorem length_cap (x : Board) (b : Bool) : x.span b ≤ x.n+2 := by
  rw [Board.span,← x.lineLength,Nat.add_comm]
  exact Nat.add_le_add_right (x.listed_line b).le _

theorem start_cap (x : Board) (b : Bool) : x.start b ≤ x.n+2 :=
  (Nat.le_add_right _ _).trans (length_cap x b)

variable (h : ∀ i, area (a i) ≤ T i)
include h

theorem overhead (i : I) : (((a i).n+2:ℕ):ℝ) ≤ T i := by
  apply le_trans _ (h i)
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact ((le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

theorem page_cap (i : I) : ((a i).n:ℝ) ≤ T i :=
  (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (overhead h i)

theorem page_budget : Budget T := fun i => by
  have v := overhead h i
  push_cast at v
  linarith [Nat.cast_nonneg (α:=ℝ) (a i).n]

theorem pay_start (t : Bool) : Paid F a (fun i => (a i).start t) T := by
  exact (pay_first a (page_budget h) (page_cap h) t).thenFixed
    ((Fixed.num 2).inc (.left)) (page_budget h)

theorem pay_span (t : Bool) : Paid F a (fun i => (a i).span t) T := by
  have v := pay_slice (F:=F) a (page_budget h) (page_cap h) true t
  exact ((pay_start h t).pair v.fst).thenFixed (Fixed.left.inc .right) (page_budget h)

end

/-! Two scalar rectangular loops and a table of row handles implement the sparse display within the billed area. -/
section
variable (a : I → Board) (g : I → X) (h : ∀ i, area (a i) ≤ T i)
  {f : (X × ℕ) × ℕ → F} (hf : Fixed F f)

section

include h hf
theorem pay_display : Paid F (fun i => (a i,g i)) (fun i => (a i).display (fun j k => f ((g i,j),k))) T := by
  have b := page_budget h
  have m := page_cap h
  have l := overhead h
  have q := Paid.input (F:=F) (T:=T) (a:=fun i => (a i,g i))
  have y := q.snd.pair (q.fst.seq ((pay_old a b m true l).pair (pay_old a b m false l)))
  have r := q.fst.seq (pay_start h true)
  have d := q.fst.seq (pay_start h false)
  have t := q.fst.seq (pay_span h true)
  have w := q.fst.seq (pay_span h false)
  have s := q.fst.seq (pay_slice a b m true true).fst
  let Y := ℕ × ℕ × ℕ × X × Mem ℕ × Mem ℕ
  have f := Fixed.var (F:=F) (X:=Y)
  have u := Fixed.var (F:=F) (X:=(Y × ℕ) × ℕ)
  have z := u.fst.fst.snd.snd.snd
  have row := z.snd.fst.get u.fst.snd
  have col := z.snd.snd.get u.snd
  have r₂ := z.snd.fst.get (u.fst.fst.snd.snd.fst.inc u.fst.snd)
  have cap (i : I) (c : Bool) : ((a i).span c:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (length_cap _ _)).trans (l i)
  have start (i : I) (c : Bool) : ((a i).start c:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (start_cap _ _)).trans (l i)
  have top := (r.pair (w.pair (r.pair y))).seq
    (f.fst.payRect f.snd.fst (((z.fst.pair row).pair col).seq hf) _ b (fun i =>
      ⟨start i true,cap i false,
        ((le_add_of_nonneg_left (by positivity : 0 ≤ ((a i).n:ℝ)+2)).trans
          (le_add_of_nonneg_right (by positivity))).trans (h i)⟩))
  have low := (s.pair (d.pair (r.pair y))).seq
    (f.fst.payRect f.snd.fst (((z.fst.pair r₂).pair col).seq hf) _ b (fun i =>
      ⟨(Nat.cast_le.mpr ((a i).listed_slice true true).le).trans (m i),start i false,
        (le_add_of_nonneg_left (by positivity)).trans (h i)⟩))
  let W := ℕ × ℕ × Grid F × Grid F
  have o := Fixed.var (F:=F) (X:=W)
  have i := Fixed.var (F:=F) (X:=W × ℕ)
  have cell := (i.snd.lt i.fst.snd.fst).by_test (i.fst.snd.snd.fst.get i.snd)
    (i.fst.snd.snd.snd.get (i.snd.dec i.fst.snd.fst))
  exact (t.pair (r.pair (top.pair low))).seq
    (o.fst.payTab (Fixed.lit 0).empty cell _ b (fun i => cap i true))

end

/-! Pay for an entire internal page from the partition header, original contact grid, signed prices, source direction, pivot and branch links. -/
section

include h hf
theorem pay_panel (u : I → Bool) :
    Paid F (fun i => (a i,g i,u i)) (fun i => (a i).panel (fun j k => f ((g i,j),k)) (u i)) T := by
  have b := page_budget h
  have m := page_cap h
  have q := Paid.input (F:=F) (T:=T) (a:=fun i => (a i,g i,u i))
  have d := (pay_slice (F:=F) a b m true true).fst.pair (pay_slice a b m true false).fst
  have r := (pay_start (F:=F) h true).pair (pay_start h false)
  have n := (pay_strip (F:=F) a b m false).fst.pair
    ((pay_hubs a b m).fst.pair (pay_pure a b m).fst)
  have y := (q.fst.pair q.snd.fst).seq (pay_display a g h hf)
  have z := (q.fst.seq (pay_ids a b m)).pair q.fst
  have w : Fixed F (fun p : Mem ℕ × ℕ => p.1 p.2) := Fixed.left.get .right
  have e := z.seq (pay_records a b m _ w)
  have p := z.seq (pay_pairs a b m _ w)
  have s := q.snd.snd.thenFixed (Fixed.var.pair (.num 1)).empty b
  exact (q.fst.seq d).pair ((q.fst.seq r).pair ((q.fst.seq n).pair
    (y.pair (e.pair (p.pair s)))))

theorem pay_inner (v : I → Mem ℤ) (u : I → Bool) (j : I → ℕ) (l : I → Mem Pointer) :
    Paid F (fun i => (a i,g i,v i,u i,j i,l i))
      (fun i => (a i).inner (fun j k => f ((g i,j),k)) (v i) (u i) (j i) (l i)) T := by
  have b := page_budget h
  have m := page_cap h
  have q := Paid.input (F:=F) (T:=T) (a:=fun i => (a i,g i,v i,u i,j i,l i))
  have y := q.snd.snd
  have d := (q.fst.pair (q.snd.fst.pair y.snd.fst)).seq (pay_panel a g h hf u)
  have p := (q.fst.pair (y.fst.pair y.snd.fst)).seq (pay_booklets a b m v u)
  have e := q.fst.seq ((pay_old a b m true (overhead h)).pair (pay_old a b m false (overhead h)))
  have w := q.fst.seq (pay_switches a b m)
  have n := q.fst.fst.fst.fst.pair (y.snd.snd.fst.pair ((Fixed.bit false).paid _ b))
  exact n.pair (d.pair (e.pair (p.pair (w.pair y.snd.snd.snd))))

end

end

end

end

end NR53.Packing
