import NR15.Scan.Receipt

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X Y : Type}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}
variable {c : X → Issue F} {a' : X → Info} {j' : X → ℕ}
  {d : X → Front.Data F} {w : X → Mem ℕ}

theorem fix_rep (p : Fixed F d) (q : Fixed F w) (u : Fixed F j') :
    Fixed F (fun k => repr (d k) (w k) (j' k)) :=
  Fixed.by_test (u.lt p.fst.fst) (q.get u) u

theorem fix_keep (p : Fixed F d) (q : Fixed F w) (u : Fixed F j') :
    Fixed F (fun k => keep (d k) (w k) (j' k)) :=
  (fix_rep p q u).eq u

theorem fix_old (a : Fixed F c) (u : Fixed F j') :
    Fixed F (fun k => atOld (unpack (c k)) (j' k)) := by
  have x := a.snd.fst.fst
  have t := x.snd.fst.get u
  have p := a.snd.fst.snd
  have y := p.snd.fst.get (fix_rep x a.fst t)
  exact p.snd.snd.get (fix_rep x a.fst (.by_test (y.eq (.num 0)) t (y.dec (.num 1))))

theorem fix_eligible (a : Fixed F c) :
    Fixed F (fun k => eligible (c k).2.1.1 (unpack (c k)).1.2 (c k).2.2.2) := by
  have v := a.snd
  have i := v.snd.snd
  have t := fix_old a i
  exact (((v.fst.snd.fst.get i).fst.neg).both (t.fst.snd.fst.eq (.num 0)).neg).both
    (t.fst.snd.snd.branch (i.eq t.fst.fst).neg (i.eq (v.fst.fst.snd.fst.get i)))

theorem fix_book (a : Fixed F c) :
    Fixed F (fun k => book (unpack (c k))) := by
  have d := a.snd.fst.fst
  have u := a.snd.snd.snd
  have t := fix_old a u
  exact a.snd.fst.snd.fst.put u ((Fixed.bit true).pair (t.fst.fst.pair
    ((read_cost d t u).div (read_cost d t t.fst.fst))))

theorem fix_origin (a : Fixed F c) :
    Fixed F (fun k => origin (unpack (c k))) :=
  a.snd.snd.snd.pair ((fix_book a).get a.snd.snd.snd).snd

theorem fix_signal (a : Fixed F c) (h : Fixed F j') :
    Fixed F (fun k => signal (unpack (c k)) (j' k)) :=
  row_cost a.snd.fst.fst (fix_origin a) h

theorem fix_hit (a : Fixed F c) (h : Fixed F j') :
    Fixed F (fun k => collides (unpack (c k)) (j' k)) := by
  have m := (fix_book a).get h
  have p := ((fix_old a h).fst.fst.eq (fix_old a a.snd.snd.snd).fst.fst).neg
  have e := (fix_signal a h).sub (m.snd.snd.mul (fix_signal a m.snd.fst))
  exact (m.fst.both p).both e.isZero.neg


end NR15.Scan
