import NR53.PinPolicy

/-! Use a constant number of linear bucket and table passes. Every pass uses scalar operations on a fixed number of cells per index. -/
set_option autoImplicit false
namespace NR53.Front
variable {F X : Type} [Field F] [DecidableEq F] {z : X → MapData F} {i : X → ℕ}
  {I : Type*} {f : X → Mem ℕ}

theorem raw_cost (u : Fixed F z) (v : Fixed F i) :
    Fixed F (fun k => rawNorm (z k) (i k)) :=
  .by_test (v.eq (mark_cost u v)) (.lit 1) (factor_cost u v)

theorem fit_cost (u : Fixed F z) (s : Fixed F f) (v : Fixed F i) :
    Fixed F (fun k => fitPin (z k) (f k) (i k)) :=
  (((wide_at_cost u v).both ((u.fst.snd.fst.get v).eq v)).both 
    ((s.get v).eq (.num 0)).neg).both (raw_cost u v).isZero.neg

theorem choice_cost (u : Fixed F z) (s : Fixed F f) (v : Fixed F i) :
    Fixed F (fun k => pinCard (z k) (f k) (i k)) := by
  have a := mark_cost u v
  have b := s.get a
  have r := Fixed.by_test (b.eq (.num 0)) a (b.dec (.num 1))
  have d := Fixed.by_test ((rate_cost u v).sameInt (.int 0)) (.num 0) (.num 1)
  exact (((wide_at_cost u v).branch r v).pair (d.pair (wide_at_cost u v))).pair ((Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0)))

variable {T : I → ℝ}

theorem chosen_cost (u : Fixed F z) (s : Fixed F f) (v : Fixed F i) :
    Fixed F (fun k => chosenNorm (z k) (f k) (i k)) := by
  have a := mark_cost u v
  have b := s.get a
  have r := Fixed.by_test (b.eq (.num 0)) a (b.dec (.num 1))
  exact (wide_at_cost u v).branch ((raw_cost u v).div (raw_cost u r)) (.lit 0)

theorem rows_paid (x : I → MapData F) (h : Budget T)
    (m : ∀ i, ((x i).1.1.2:ℝ) ≤ T i) (n : ∀ i, ((x i).1.1.1:ℝ) ≤ T i) :
    Paid F x (fun k => rowVotes (x k)) T := by
  have s := Fixed.var (F:=F) (X:=MapData F)
  have j := Fixed.var (F:=F) (X:=MapData F × ℕ)
  have d := s.fst.fst.snd.bucket (j.fst.fst.snd.fst.get j.snd) (.bit true) x h m
  have a := Fixed.var (F:=F) (X:= MapData F × Mem ℕ)
  have b := Fixed.var (F:=F) (X:=(MapData F × Mem ℕ) × ℕ)
  exact (Paid.input.pair d).seq (a.fst.fst.fst.fst.bucket
    (mark_cost b.fst.fst b.snd) (fit_cost b.fst.fst b.fst.snd b.snd) _ h n)

theorem votes_paid (x : I → MapData F) (h : Budget T)
    (m : ∀ i, ((x i).1.1.2:ℝ) ≤ T i) (n : ∀ i, ((x i).1.1.1:ℝ) ≤ T i) :
    Paid F x (fun k => votes (x k)) T := by
  have s := Fixed.var (F:=F) (X:=MapData F)
  have j := Fixed.var (F:=F) (X:=MapData F × ℕ)
  have p := (wide_at_cost j.fst j.snd).both (raw_cost j.fst j.snd).isZero.neg
  have g := mark_cost j.fst j.snd
  have a := s.fst.fst.fst.bucket g p x h n
  have b := s.fst.fst.fst.bucket g (p.both ((j.fst.fst.snd.fst.get j.snd).eq j.snd)) x h n
  have r := rows_paid (F:=F) x h m n
  apply (Paid.input.fst.fst.fst.pair (r.pair (b.pair a))).seq
  have t := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ × Mem ℕ × Mem ℕ) × ℕ)
  have y := t.fst.snd.fst.get t.snd
  have z := t.fst.snd.snd.fst.get t.snd
  exact Fixed.left.payTab (.num 0) (.by_test (y.eq (.num 0))
    (.by_test (z.eq (.num 0)) (t.fst.snd.snd.snd.get t.snd) z) y) _ h n

theorem reselect_paid (x : I → MapData F) (h : Budget T)
    (m : ∀ i, ((x i).1.1.2:ℝ) ≤ T i) (n : ∀ i, ((x i).1.1.1:ℝ) ≤ T i) :
    Paid F x (fun k => reselect (x k)) T := by
  have a := Fixed.var (F:=F) (X:=MapData F × Mem ℕ)
  have b := Fixed.var (F:=F) (X:=(MapData F × Mem ℕ) × ℕ)
  have v := Paid.input.pair (votes_paid (F:=F) x h m n)
  have d := v.seq (a.fst.fst.fst.fst.payTab (zero_cost (.num 0))
    (choice_cost b.fst.fst b.fst.snd b.snd) _ h n)
  have r := v.seq (a.fst.fst.fst.fst.payTab (.lit 0)
    (chosen_cost b.fst.fst b.fst.snd b.snd) _ h n)
  have t := v.fst.fst
  have z := ((Fixed.bit (X:=MapData F) (F:=F) false).pair
    ((Fixed.num 0).pair (Fixed.lit 0))).empty
  exact (t.fst.pair (t.snd.fst.pair (t.snd.snd.fst.pair r))).pair
    ((z.paid x h).pair (((Fixed.num 0).empty.paid _ h).pair d))

theorem reselect_cost (x : I → MapData F) :
    Paid F x (fun k => reselect (x k)) (fun k => aspect (x k).1) :=
  reselect_paid _ (fun _ => aspect_bound _) (fun _ => (aspect_box _).1)
    (fun _ => (aspect_box _).2.1)

theorem guided_cost (x : I → Data F) :
    Paid F x (fun k => guided (x k)) (fun k => aspect (x k)) :=
  (steer_cost _).seq (reselect_cost _)

end NR53.Front
