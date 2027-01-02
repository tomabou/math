import NR15.Tier.VbValue
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open Classical NR53 NR53.Phys NR53.Front NR53.Phys.Bands NR53.Phys.Bands.Level NR53.Phys.Bands.Level.Print
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {A₀ : X → Hand F} {B₀ : X → Evidence F} {f : X → Print.File F}
  {u v : X → Roll.Addr} {i j e b k l : X → ℕ}

set_option maxHeartbeats 800000 in
theorem cost_contact (a₀ : Fixed F A₀) (b₀ : Fixed F B₀) (w : Fixed F i) (q : Fixed F k) :
    Fixed F (fun x => contact (A₀ x) (B₀ x) (i x) (k x)) :=
  (a₀.pair (b₀.pair (w.pair q))).seq (show Fixed F (fun z : Hand F × Evidence F × ℕ × ℕ =>
    contact z.1 z.2.1 z.2.2.1 z.2.2.2) by circuit)

theorem cost_delta (a₀ : Fixed F A₀) (b₀ : Fixed F B₀) (p : Fixed F f) (w : Fixed F i) (q : Fixed F k) (d : Fixed F b) :
    Fixed F (fun x => delta (A₀ x) (B₀ x) (f x) (i x) (k x) (b x)) := by
  have m := p.snd.snd.snd.fst.get q
  have l := cost_pivot p m.fst
  have h := cost_and (m.snd.fst.eq d) (cost_and (d.lt (cost_last p m.fst))
    (cost_and (l.lt (fixed_count p.snd.fst)) (cost_ne w l)))
  exact Fixed.by_test h
    ((cost_fund p.snd.fst w (cost_min d (cost_first p m.fst)) d).mul
      (cost_contact a₀ b₀ l q)) (.lit 0)

theorem cost_front (a₀ : Fixed F A₀) (b₀ : Fixed F B₀) (p : Fixed F f) (w : Fixed F u) (q : Fixed F v) (d : Fixed F b) :
    Fixed F (fun x => front (A₀ x) (B₀ x) (f x) (u x) (v x) (b x)) := by
  have h := cost_and ((Fixed.num 0).lt d) (cost_and (cost_show p w d) (cost_show p q d))
  exact Fixed.by_test h ((cost_contact a₀ b₀ w.snd.fst q.snd.fst).sub
    (cost_delta a₀ b₀ p w.snd.fst q.snd.fst d)) (.lit 0)

def assess (a₀ : Hand F) (b₀ : Evidence F) (f : Print.File F) (a c : Roll.Addr) (p q : ℕ) : F :=
  let o := if a.2.1 < Level.count f.2.1 then
      if c.2.1 < Level.count f.2.1 then 0 else front a₀ b₀ f a c p
    else if c.2.1 < Level.count f.2.1 then -front a₀ b₀ f c a q else 0
  if a.1 = f.1 then
    if c.1 = f.1 then
      if a.2.2 then (if c.2.2 then 0 else -1) else (if c.2.2 then 1 else 0)
    else 0
  else if c.1 = f.1 then 0 else
    if a.2.2 then if c.2.2 then 0 else inAt f a c p
    else if c.2.2 then -inAt f c a q else o

theorem cost_assess (a₀ : Fixed F A₀) (b₀ : Fixed F B₀) (p : Fixed F f) (w : Fixed F u) (q : Fixed F v) (d : Fixed F b)
    (m : Fixed F e) :
    Fixed F (fun x => assess (A₀ x) (B₀ x) (f x) (u x) (v x) (b x) (e x)) := by
  have a := w.snd.fst.lt (fixed_count p.snd.fst)
  have c := q.snd.fst.lt (fixed_count p.snd.fst)
  have o := Fixed.by_test a (Fixed.by_test c (.lit 0) (cost_front a₀ b₀ p w q d))
    (Fixed.by_test c (((Fixed.lit 0).sub (cost_front a₀ b₀ p q w m)).congr (fun _ => zero_sub _))
      (.lit 0))
  have l := q.snd.snd
  have t := q.fst.eq p.fst
  exact Fixed.by_test (w.fst.eq p.fst)
    (Fixed.by_test t (w.snd.snd.branch (l.branch (.lit 0) (.lit (-1)))
      (l.branch (.lit 1) (.lit 0))) (.lit 0))
    (Fixed.by_test t (.lit 0)
      (w.snd.snd.branch (l.branch (.lit 0) (cost_inAt p w q d))
        (l.branch (((Fixed.lit 0).sub (cost_inAt p q w m)).congr (fun _ => zero_sub _))
          o)))

theorem paid_entry (a₀ : Fixed F A₀) (b₀ : Fixed F B₀) (p : Fixed F f) (w : Fixed F u) (q : Fixed F v) (y : I → X) :
    Paid F y (fun t => entry (A₀ (y t)) (B₀ (y t)) (f (y t)) (u (y t)) (v (y t)))
      (fun t => search (f (y t)).2.1) := by
  have l := paid_meet p w.snd.fst q.snd.fst y
  have r := paid_meet p q.snd.fst w.snd.fst y
  have g := Fixed.var (F:=F) (X:=X × ℕ × ℕ)
  exact (Paid.input.pair (l.pair r)).thenFixed
    (cost_assess (g.fst.seq a₀) (g.fst.seq b₀) (g.fst.seq p) (g.fst.seq w) (g.fst.seq q) g.snd.fst g.snd.snd)
    (fun _ => search_pos _)


end NR15.Tier.Deal.Mini
