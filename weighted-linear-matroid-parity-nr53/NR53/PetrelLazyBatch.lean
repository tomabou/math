import NR53.EntryReadBill

/-! Pointwise access to a virtual stamp. A price and a motion can be read with constant scalar work, even though materializing all prices and motions would require a full pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Pulse.Journal.Stream.ByIndex
open EchoCheck Wires
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open Alarm
variable {B : Grid F} {r : Alarm.Record} {z : Cabinet F}
variable {x : I → X} {p : X → Stamp} {i j : X → ℕ} {A : I → Grid F}
  {d : X → Alarm.Record} {e : X → Token} {cap : I → ℕ}

section

structure Access (F : Type) [Field F] [DecidableEq F] (p : X → Stamp) : Prop where
  dims : Fixed F (fun x => (p x).1)
  keys : Fixed F (fun x => pins (p x))
  groups : Fixed F (fun x => group (p x))
  base : Fixed F (fun x => origin (p x))
  rates : Fixed F (fun x : X × ℕ => speed (p x.1) x.2)
  prices : Fixed F (fun x : X × ℕ => price (p x.1) x.2)

theorem Access.pull {Y : Type} {g : Y → X} (v : Access F p) (a : Fixed F g) :
    Access F (fun y => p (g y)) := by
  have e : Fixed F (fun y : Y × ℕ => (g y.1,y.2)) := (Fixed.left.seq a).pair Fixed.right
  exact ⟨a.seq v.dims,a.seq v.keys,a.seq v.groups,a.seq v.base,e.seq v.rates,e.seq v.prices⟩

theorem Access.motion (v : Access F p) (l : Fixed F i) :
    Fixed F (fun y => speed (p y) (i y)) :=
  (Fixed.var.pair l).seq v.rates

theorem Access.quote (v : Access F p) (l : Fixed F i) :
    Fixed F (fun y => tab 0 (p y).1.1 (price (p y)) (i y)) :=
  .by_test (l.lt v.dims.fst) ((Fixed.var.pair l).seq v.prices) (.int 0)

variable (u : Visible x p A T)
include u

theorem indexed_read_guarded (v : Access F p) (a : Fixed F j) (b : Fixed F i) :
    Paid F x (fun k => if j (x k) < (p (x k)).1.2+1 ∧ i (x k) < (p (x k)).1.1+1
      then A k (j (x k)) (i (x k)) else 0) T := by
  let f := fun k => j (x k) < (p (x k)).1.2+1 ∧ i (x k) < (p (x k)).1.1+1
  have r : Budget T := Held.Cells.budget u
  apply Paid.test (p:=f) r (yesAnd (a.lt (v.dims.snd.inc (.num 1)))
    (b.lt (v.dims.fst.inc (.num 1))) |>.paid x r)
  · exact ((Held.Cells.pull u (fun k : {k // f k} => k.val)).get a b
      (fun k => k.property.1) (fun k => k.property.2)).congr
        (fun k => (ite_eq_left k.property).symm)
  exact ((Fixed.lit (F:=F) 0).paid (fun k : {k // ¬f k} => x k.val) (fun k => r k.val)).congr
    (fun k => (ite_eq_right k.property).symm)

end

/-! Charge the same scalar gate tests against a live rectangle under pointwise stamp access. -/
section

theorem indexed_tie_cost (v : Access F p) (l : Fixed F i) (G : X → Grid F) :
    Fixed F (fun t => tied (snapshot (p t) (G t)) (speed (p t)) (i t)) := by
  have z := v.keys.get l
  have m := v.dims.snd
  have a := (z.lt m).boolean (l.lt m)
  exact ((((v.motion l).fst.both (apartN z l)).both
    ((v.quote z).sameInt (v.quote l))).both a).congr
    (fun _ => by simp [tied];rfl)

variable (u : Visible x p A T) (v : Access F p)
include u v

theorem indexed_source_read (l : Fixed F i) :
    Paid F x (fun k => lightSource (snapshot (p (x k)) (A k)) (i (x k))) T := by
  have h := Held.Cells.budget u
  have a := indexed_read_guarded u v (.num 0) (l.inc (.num 1))
  have b := ((v.base).plus (v.quote l)).sameInt (.int 0)
  refine (select h (b.paid x h) a ((Fixed.lit (F:=F) 0).paid x h)).congr ?_
  intro k
  simp [lightSource,snapshot,chart,tab]

theorem indexed_rectangle_read (a : Fixed F j) (b : Fixed F i) :
    Paid F x (fun k => (chart (p (x k)) (A k)).2.2.1 (j (x k)) (i (x k))) T := by
  have h := Held.Cells.budget u
  have q := indexed_read_guarded u v (a.inc (.num 1)) (b.inc (.num 1))
  have g := v.groups
  have c := (g.get a).eq (g.get b)
  refine (select h (c.paid x h) ((Fixed.lit (F:=F) 0).paid x h) q).congr ?_
  intro k
  by_cases hj : j (x k) < (p (x k)).1.2
  · by_cases hi : i (x k) < (p (x k)).1.1 <;>
      by_cases eq : (p (x k)).2.1.2 (j (x k)) = (p (x k)).2.1.2 (i (x k)) <;>
      simp [hj,hi,chart,gate,group,rectangle,tab,eq]
  simp [hj,chart,rectangle,tab]

theorem indexed_edge_read (a : Fixed F j) (b : Fixed F i) :
    Paid F x (fun k => equalEdge (snapshot (p (x k)) (A k)) (j (x k)) (i (x k))) T := by
  have h := Held.Cells.budget u
  have z := (Fixed.lit (F:=F) 0).paid x h
  have q := ((v.quote a).plus (v.quote b)).sameInt (.int 0)
  have r := (indexed_rectangle_read u v b a).thenFixed ((Fixed.lit 0).sub Fixed.var) h
  exact select h (q.paid x h)
    (select h ((a.lt v.dims.snd).paid x h) (indexed_rectangle_read u v a b)
      (select h ((b.lt v.dims.snd).paid x h) r z)) z

end

/-! Read the source and contact equations without precomputing a speed array. -/
section
variable (u : Visible x p A T) (v : Access F p)

section

include u v

theorem indexed_base_line (l : Fixed F i) :
    Paid F x (fun k => source (snapshot (p (x k)) (A k)) (speed (p (x k))) (i (x k))) T := by
  have h := Held.Cells.budget u
  have g := (v.keys.get l)
  have z := l.pair (Fixed.lit (F:=F) 0)
  have c := smallerZ (v.motion l).snd (.int 1)
  exact select h (c.paid x h) (((l.paid x h).pair (indexed_source_read u v g)).pair
    ((z.paid x h).pair (indexed_source_read u v l))) ((z.pair (z.pair (.lit 0))).paid x h)

theorem indexed_body_line (a : Fixed F j) (b : Fixed F i) :
    Paid F x (fun k => contactEq (snapshot (p (x k)) (A k)) (speed (p (x k)))
      (j (x k)) (i (x k))) T := by
  have h := Held.Cells.budget u
  have g := v.keys
  have c := yesAnd (smallerZ ((v.motion a).snd.plus (v.motion b).snd) (.int 0))
    (apartN (g.get a) (g.get b))
  have s := (b.paid x h).pair (indexed_edge_read u v a (g.get b))
  have t := (a.paid x h).pair (indexed_edge_read u v (g.get a) b)
  exact select h (c.paid x h) (s.pair (t.pair (indexed_edge_read u v a b)))
    (((b.pair (.lit 0)).pair ((a.pair (.lit 0)).pair (.lit 0))).paid x h)

theorem indexed_charge_line (g : Fixed F e) :
    Paid F x (fun k => lineEq (snapshot (p (x k)) (A k)) (speed (p (x k))) (e (x k))) T := by
  have h := Held.Cells.budget u
  have a := fixed_row g
  have b := fixed_col g
  exact select h ((a.lt v.dims.snd).paid x h) (indexed_body_line u v a b) (indexed_base_line u v b)

end

/-! Obtain the candidate at a named column, its mate or the contact itself. -/
section

include u v

theorem indexed_near_cost (l : Fixed F i) :
    Paid F x (fun k => near (snapshot (p (x k)) (A k)) (speed (p (x k))) (i (x k))) T := by
  have g := indexed_tie_cost v l (fun _ _ _ => 0)
  exact ((l.pair (g.branch (.lit 0) (.lit 1))).pair
    ((l.pair (.lit 0)).pair (.lit 0))).paid x (Held.Cells.budget u)

theorem indexed_mate_cost (f : Fixed F e) :
    Paid F x (fun k => near (snapshot (p (x k)) (A k)) (speed (p (x k)))
      (mateIndex (snapshot (p (x k)) (A k)) (e (x k)))) T :=
  indexed_near_cost u v (.by_test ((fixed_row f).lt v.dims.snd) (fixed_row f) (fixed_col f))

theorem indexed_pick_cost (r : Fixed F d) (l : Fixed F i) :
    Paid F x (fun k => pick (snapshot (p (x k)) (A k)) (speed (p (x k)))
      (d (x k)) (i (x k))) T := by
  have h := Held.Cells.budget u
  have j := l.dec r.fst
  exact select h ((l.lt r.fst).paid x h) (indexed_near_cost u v (fixed_col (r.snd.get l)))
    (select h ((j.lt r.fst).paid x h) (indexed_mate_cost u v (r.snd.get j))
      (indexed_charge_line u v (r.snd.get (j.dec r.fst))))

end

end

/-! Form all equations, solve the sparse system and expose a flag and corrections vector from a single bounded run. -/
section
variable {U : I → ℝ}

theorem indexed_reading_all (u : Visible x p A U) (h : Budget T)
    (v : Access F p) (r : Fixed F d) (l : ∀ k, (count (d (x k)):ℝ)*U k ≤ T k) :
    Paid F x (fun k => input (snapshot (p (x k)) (A k)) (speed (p (x k))) (d (x k))) T := by
  have n : Fixed F (fun t => count (d t)) := r.fst.inc (r.fst.inc r.fst)
  have b := (Fixed.num (F:=F) (X:=X) 0).pair (.lit 0)
  have c := b.pair (b.pair (.lit 0))
  have a := n.paid x h
  have s := Held.Cells.budget u
  refine a.pair (Paid.tabulate h s 1 (fun k => by rw [Nat.cast_one,one_mul];exact l k) a (c.paid x h) ?_)
  let J := Tick (fun k => count (d (x k)))
  let t := fun j : J => (x j.1,j.2.val)
  have g := (Held.Cells.pull u (fun j : J => j.1)).advance (y:=t) Fixed.left
  exact indexed_pick_cost (p:=fun t : X × ℕ => p t.1) g (v.pull Fixed.left)
    (Fixed.left.seq r) Fixed.right

theorem indexed_launch (u : Visible x p A U) (h : Budget T)
    (v : Access F p) (r : Fixed F d)
    (l : ∀ k, (count (d (x k)):ℝ)*U k ≤ T k)
    (w : ∀ k, (work (p (x k)).1.1 (d (x k)).1:ℝ) ≤ T k) :
    Paid F x (fun k => inspect (p (x k)) (A k) (d (x k))) T :=
  paid_sparse h (indexed_reading_all u h v r l) (v.dims.fst.paid x h) w

theorem indexed_paid_frame {f : X → Held.Frame F} (v : Access F p) (r : Fixed F d) (l : Fixed F f)
    (q : ∀ k, Held.Stored (f (x k)) (cap k))
    (a : ∀ k, (p (x k)).1.2 < (f (x k)).1.1)
    (b : ∀ k, (p (x k)).1.1 < (f (x k)).1.2)
    (ord : ∀ k, (p (x k)).1.2 ≤ (p (x k)).1.1) :
    Paid F x (fun k => inspect (p (x k)) (Held.view (f (x k))) (d (x k)))
      (fun k => (bill (p (x k)).1.1 (cap k) (d (x k)):ℝ)) := by
  let U := fun k => ((cap k + 1:ℕ):ℝ)
  have u : Budget U := fun k => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have g := frame l q a b ord u (fun k => Nat.cast_le.mpr (Nat.le_succ _))
  refine indexed_launch g (fun k => Nat.one_le_cast.mpr (bill_one ..)) v r ?_ ?_
  · intro k
    unfold U
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_right _ _))
  intro k
  exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

end

end NR53.Front.Pulse.Journal.Stream.ByIndex
