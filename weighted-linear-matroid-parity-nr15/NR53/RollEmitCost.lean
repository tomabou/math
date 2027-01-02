import NR53.RollPageCost
import NR53.RollMatrix
import NR53.GridCost
import NR53.RollPopCost

/-! One physical entry costs a logarithm in the number of
published levels, including all scalar tests of the search. -/
set_option autoImplicit false
namespace NR53.Phys.Roll
open Matrix Finset Skew Skew.Hubs Front
variable {F : Type} [Field F] {n : ℕ}
variable [DecidableEq F] {X : Type}
  {x : X → Layer F} {f : X → File F} {y : X → Page F}
  {i j e : X → ℕ} {u v : X → Addr} {b : X → Bool}

theorem block_cost (w : Fixed F y) (l : Fixed F i) (r : Fixed F j) :
    Fixed F (fun k => block (y k) (i k) (j k)) := by
  have a := w.snd.snd.fst
  exact w.fst.branch (edge_cost a.fst l r)
    (((piece_cost w l).both (piece_cost w r)).branch
      (edge_cost (top_cost (a.snd.snd.get l)).snd.snd.snd l r) (.lit 0))

theorem wire_cost (w : Fixed F y) (l : Fixed F i) :
    Fixed F (fun k => wire (y k) (i k)) :=
  w.fst.branch (.lit 0) (Fixed.by_test (l.eq w.snd.fst) (.lit 1)
    ((piece_cost w l).branch (top_cost (w.snd.snd.fst.snd.snd.get l)).snd.snd.fst (.lit 0)))

theorem exposed_cost (w : Fixed F y) (r : Fixed F u) :
    Fixed F (fun k => exposed (y k) (u k)) :=
  (w.snd.snd.snd.get r.snd.fst).eq r.fst

theorem inner_cost (w : Fixed F f) (l : Fixed F u) (r : Fixed F v) :
    Fixed F (fun k => inner (f k) (u k) (v k)) := by
  have y := w.snd.snd.snd.get l.fst
  exact r.snd.snd.branch (.lit 0) (Fixed.by_test (l.fst.eq r.fst) (.lit (-1))
    (Fixed.by_test (r.fst.lt l.fst)
      ((exposed_cost y r).branch (wire_cost y r.snd.fst) (.lit 0)) (.lit 0)))

theorem outer_cost (w : Fixed F f) (m : Fixed F e) (l : Fixed F u) (r : Fixed F v) :
    Fixed F (fun k => outer (f k) (e k) (u k) (v k)) := by
  have y := w.snd.snd.snd.get m
  exact Fixed.by_test (l.fst.lt m) (Fixed.by_test (r.fst.lt m)
    (((exposed_cost y l).both (exposed_cost y r)).branch
      (block_cost y l.snd.fst r.snd.fst) (.lit 0)) (.lit 0)) (.lit 0)

theorem test_cost (w : Fixed F f) (l : Fixed F i) (r : Fixed F j) (m : Fixed F e) :
    Fixed F (fun k => test (f k) (i k) (j k) (e k)) := by
  have y := w.snd.snd.snd.get (m.inc (.num 1))
  exact Fixed.by_test (m.lt w.fst) ((group_cost y l).eq (group_cost y r)) (.bit true)

abbrev Lookup (F : Type) := File F × Addr × Addr

theorem value_cost :
    Paid F (@id (Lookup F)) (fun x => value x.1 x.2.1 x.2.2)
      (fun x => (logFactor x.1.1:ℝ)) := by
  let W := fun x : Lookup F => (logFactor x.1.1:ℝ)
  have b : Budget W := Budget.of_nat fun _ => logFactor_pos _
  have z := Fixed.var (F := F) (X := Lookup F × ℕ)
  have a := z.fst.fst
  have l := z.fst.snd.fst
  have r := z.fst.snd.snd
  have h := test_cost a l.snd.fst r.snd.fst z.snd
  have g := Fixed.var (F := F) (X := Lookup F)
  have m := Bisect.paid (a := id) (f := fun i : Lookup F =>
    test i.1 i.2.1.2.1 i.2.2.2.1) (T := fun _ => 1) (fun _ => le_rfl)
    g.fst.fst (h.paid id (fun _ => le_rfl))
  have c := (inner_cost a r l)
  have d := ((Fixed.lit 0).sub c).congr (fun _ => zero_sub _)
  exact (Paid.input.pair (m.mono (fun i => le_of_eq (mul_one _)))).thenFixed
    (l.snd.snd.branch (inner_cost a l r)
      (r.snd.snd.branch d (outer_cost a (z.snd.inc (.num 1)) l r))) b

/-! Preparing the addresses and deciding which value to emit. -/
section
variable {m : X → Mem ℕ} {p r : X → ℕ} {d : X → F}

theorem axis_cost (t : Fixed F m) (l : Fixed F j) : Fixed F (fun k => axisId (m k) (j k)) :=
  ((Fixed.num 2).times (t.get (l.quot (.num 2)))).inc (l.rem (.num 2))

theorem unit_cost (h : Fixed F i) (l : Fixed F j) :
    Fixed F (fun k => unit F (i k) (j k)) :=
  Fixed.by_test (h.eq l) (.lit 1) (.lit 0)

theorem cell_cost (a : Fixed F r) (h : Fixed F p) (t : Fixed F m) (w : Fixed F f)
    (l : Fixed F i) (z : Fixed F j) (c : Fixed F d) :
    Fixed F (fun k => cell (r k) (p k) (m k) (f k) (i k) (j k) (d k)) := by
  have e := z.quot (.num 2)
  have v := Fixed.by_test (l.lt (a.inc w.fst)) c (.lit 0)
  have u := axis_cost t z
  exact Fixed.by_test (e.lt h) (Fixed.by_test (u.lt a) (unit_cost l u) v)
    (Fixed.by_test ((z.rem (.num 2)).eq (.num 1))
      (unit_cost l ((a.inc w.fst).inc (e.dec h))) v)

abbrev Position (F : Type) := (Format F × ℕ) × ℕ

/-! Charge every matrix entry including initialized unit columns.
The logarithm is in the number of pages, independent of the weights. -/
section

def height (x : Format F) := x.1.1+x.2.2.1+x.2.2.1
def width (x : Format F) := 2*(x.1.2+x.2.2.1)
noncomputable def line (x : Format F) : ℝ :=
  ((width x:ℝ)+1) * (logFactor x.2.2.1:ℝ)
noncomputable def priceOut (x : Format F) : ℝ := ((height x:ℝ)+1)*line x

omit [Field F] [DecidableEq F] in
theorem line_bound : Budget (line (F := F)) :=
  Budget.mul (fun _ => by simp) (Budget.of_nat fun _ => logFactor_pos _)

omit [Field F] [DecidableEq F] in
theorem out_bound : Budget (priceOut (F := F)) :=
  Budget.mul (fun _ => by simp) line_bound

theorem height_cost : Fixed F (height (F := F)) := by
  have g := Fixed.var (X := Format F) (F := F)
  exact (g.fst.fst.inc g.snd.snd.fst).inc g.snd.snd.fst

theorem width_cost : Fixed F (width (F := F)) := by
  have g := Fixed.var (X := Format F) (F := F)
  exact (Fixed.num 2).times (g.fst.snd.inc g.snd.snd.fst)

end

end

/-! Complete readout, including the membership of every row
in every cut and all orientation and price arithmetic. -/
section
variable {m : X → Mem ℕ} {p r : X → ℕ} {d : X → F}

omit [Field F] [DecidableEq F] in
theorem area (x : Format F) :
    (x.2.2.1:ℝ) ≤ priceOut x ∧ (height x:ℝ) ≤ priceOut x ∧
    (x.2.2.1:ℝ)*height x ≤ priceOut x := by
  have l : (x.2.2.1:ℝ)+1 ≤ line x := by
    have a : x.2.2.1 ≤ width x := by unfold width; omega
    have b : 1 ≤ (logFactor x.2.2.1:ℝ) := by exact_mod_cast logFactor_pos x.2.2.1
    exact le_trans (add_le_add_left (Nat.cast_le.mpr a) _)
      (le_mul_of_one_le_right (by positivity) b)
  have u := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ (height x:ℝ)+1 by positivity)
  unfold priceOut
  refine ⟨le_trans ?_ u,le_trans ?_ u,le_trans ?_ u⟩
  all_goals nlinarith [Nat.cast_nonneg (α := ℝ) (height x),Nat.cast_nonneg (α := ℝ) x.2.2.1]

end

end NR53.Phys.Roll
