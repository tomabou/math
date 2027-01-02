import NR53.AlarmLeaves
import NR53.AlarmMove
import NR53.AlarmLaneCost
import NR53.AlarmEvent
import NR53.AlarmScalar

/-! Initialize the clocks by one point operation for each target, including any padding. Empty source tournaments are constant zero arrays and need no leaf-by-leaf copying. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}

section
open Tournament
variable {z : Lane} {P Q : Targets} {K : Grid ℕ} {q : ℕ × ℕ}

def loading (d : ℕ) (P : Targets) :=
  scan (Seg.blank rules) (fun j z =>
    changeAt d z (j,j+1) (force (j,P j)))

def prior (P : Targets) (k : ℕ) : Mem Atom :=
  fun j => if j < k then (j,P j) else seed

def beginAt (d p : ℕ) (P : Targets) : Lane := (loading d P p,fun _ _ => 0)

theorem loading_maps : maps d (loading d P k) (prior P k) := by
  induction k with
  | zero =>
    have u : prior P 0 = fun _ => seed := by funext i;simp [prior]
    rw [u];exact maps.empty
  | succ k ih =>
    have e := ih.write (q:=(k,k+1)) (u:=force (k,P k))
    have a : range (k,k+1) (force (k,P k)) (prior P k) = prior P (k+1) := by
      funext i
      rw [range_point]
      by_cases g : i = k
      · subst i;simp [act,force,prior]
      rw [store_other _ _ g,prior,prior]
      split_ifs <;> first | rfl | omega
    rw [a] at e
    exact e

theorem empty_good : Good n (fun _ => 0) (fun _ => 0) := by
  intro i;simp [node,best]

theorem begin_tracks : Tracks n d P (fun _ _ => 0) (beginAt d (2^d) P) := by
  refine ⟨fun _ _ => empty_good,?_⟩
  apply Seg.Packed.congr (loading_maps (d:=d) (P:=P) (k:=2^d))
  intro j v
  have a : j < 2^d := by simpa [Seg.region] using v
  simp [prior,a,encode,beginAt]

end

/-! Opening a bank costs width times depth. Changing an interval costs one depth. Elapsing an arbitrary time costs a bounded number of operations. -/
section
variable {x : I → X} {z₁ : X → Tree} {q₁ : X → ℕ × ℕ} {u₁ : X → Tag} {h₁ : X → Panel} {t₁ d₁ j₁ i₁ : X → ℕ} {p₁ b₁ e₁ y₁ : X → ℤ} {f : X → Bool}
variable {f₁ : X → Lane} {m₁ w₁ : X → ℕ} {g₁ : X → Mem ℕ}

theorem fixed_elapse (v : Fixed F f₁) (r : Fixed F i₁) :
    Fixed F (fun t => elapse (f₁ t) (i₁ t)) :=
  (machine.fixed_stamp v.fst (Fixed.num 0) (fixed_advance r)).pair v.snd

theorem swing_paid (e : Fixed F d₁) (v : Fixed F f₁) (g : Fixed F q₁) (u : Fixed F i₁)
    (r : Fixed F t₁) (w : ∀ i, t₁ (x i) = 2^d₁ (x i))
    (l : ∀ i, (d₁ (x i):ℝ)+1 ≤ T i) :
    Paid F x (fun i => swing (d₁ (x i)) (f₁ (x i)) (q₁ (x i)) (i₁ (x i))) T := by
  have b : Budget T := fun i => (by simp : (1:ℝ) ≤ (d₁ (x i):ℝ)+1).trans (l i)
  have a := ((g.fst.lt r).both (g.snd.eq (g.fst.inc (.num 1)))).paid x b
  have c := (inspect_paid e v g.fst r w l).fst
  have h := Fixed.var (F:=F) (X:=Bool × ℕ × ℕ)
  have y : Paid F x (fun i => redundant (d₁ (x i)) (f₁ (x i)) (q₁ (x i)) (i₁ (x i))) T :=
    ((a.pair (c.pair (u.paid x b))).thenFixed
      (h.fst.both (h.snd.fst.eq h.snd.snd)) b).congr (fun i => by rw [w i];rfl)
  have z := change_paid e v.fst g (fixed_change u) r w l
  exact (Paid.choose b y ((v.fst.paid x b).pull Subtype.val)
    (z.pull Subtype.val)).pair (v.snd.paid x b)

theorem fixed_blank : Fixed F (fun _ : X => Seg.blank rules) :=
  (machine.empty.pair machine.unit).empty

theorem begin_paid {a₁ : X → Targets} (e : Fixed F d₁) (a : Fixed F a₁)
    (r : Fixed F t₁) (w : ∀ i, t₁ (x i) = 2^d₁ (x i)) (b : Budget T)
    (l : ∀ i, t₁ (x i)*((d₁ (x i):ℝ)+1) ≤ T i) :
    Paid F x (fun i => beginAt (d₁ (x i)) (t₁ (x i)) (a₁ (x i))) T := by
  refine Paid.pair ?_ ((Fixed.num 0).empty.empty.paid x b)
  refine Paid.loop (s:=fun i => loading (d₁ (x i)) (a₁ (x i)))
    (U:=fun i => (d₁ (x i):ℝ)+1) b (fun _ => by simp) 1
    (by simpa using l) (r.paid x b) (fixed_blank.paid x b) ?_
  have v := Fixed.var (F:=F) (X:=(X × ℕ) × Tree)
  have j := v.fst.snd
  have y := v.fst.fst
  exact change_paid (y.seq e) v.snd (j.pair (j.inc (Fixed.num 1)))
    (fixed_force (j.pair ((y.seq a).get j))) (y.seq r) (fun i => w i.1) (fun _ => le_rfl)

/-! Candidate selection uses exactly two scalar time evaluations at the root, followed by a logarithmic source walk and a scalar deadline check. -/
section
variable {a₁ : X → Atom} {k₁ : X → Ticket}

theorem fixed_atTime (e : Fixed F e₁) (u : Fixed F a₁) :
    Fixed F (fun t => atTime (e₁ t) (a₁ t)) :=
  fixed_doubled (e.minus u.snd.snd) (fixed_bucket u)

theorem fixed_lead (e : Fixed F e₁) (r : Fixed F h₁) :
    Fixed F (fun t => lead (e₁ t) (h₁ t)) := by
  have a := r.snd.fst
  have b := r.snd.snd
  exact a.fst.branch (b.fst.branch
    (((fixed_atTime e a.snd).le (fixed_atTime e b.snd)).by_test a b) a) b

theorem offer_paid (e : Fixed F e₁) (a : Fixed F m₁) (v : Fixed F f₁)
    (b : Budget T) (h : ∀ i, (logFactor (2*m₁ (x i)):ℝ) ≤ T i) :
    Paid F x (fun i => offer (e₁ (x i)) (m₁ (x i)) (f₁ (x i))) T := by
  have u := fixed_lead e (v.fst.get (.num 0)).fst
  have r := Tournament.paid_winner b (a.paid x b) ((v.snd.get u.snd.fst).paid x b) h
  exact (u.fst.paid x b).pair (((fixed_atTime e u.snd).paid x b).pair
    ((u.snd.fst.paid x b).pair r))

end

/-! A paid proposal from each direction and a fixed comparison yield a tagged winning proposal. The Boolean tag is retained separately. -/
section
variable {u : X → Plan} {z : X → Banks} {e : X → Addr} {a b : X → Ticket}
  {A : Type} {r : X → Twin A} {v : X → A}

def Fits (u : Plan) (c : ℝ) :=
  ∀ b, (depth u b:ℝ)+1 ≤ c ∧ (logFactor (2*sources u b):ℝ) ≤ c

theorem Fits.one {u : Plan} {c : ℝ} (h : Fits u c) : 1 ≤ c :=
  (by simp : (1:ℝ) ≤ (depth u true:ℝ)+1).trans (h true).1

theorem fixed_side (l : Fixed F r) (g : Fixed F f) :
    Fixed F (fun t => side (r t) (f t)) :=
  g.branch l.fst l.snd

theorem fixed_changeSide (l : Fixed F r) (g : Fixed F f) (p : Fixed F v) :
    Fixed F (fun t => changeSide (r t) (f t) (v t)) :=
  g.branch (p.pair l.snd) (l.fst.pair p)

theorem fixed_precedes (l : Fixed F a) (g : Fixed F b) :
    Fixed F (fun t => precedes (a t) (b t)) :=
  l.fst.branch (g.fst.branch (l.snd.fst.le g.snd.fst) (Fixed.bit true)) (Fixed.bit false)

def chosen (u : Plan) (z : Banks) := (bestSide u z,winning u z)
def selectTicket (t : Twin Ticket) := let l := precedes t.1 t.2; (l,side t l)

theorem select_eq (u : Plan) (z : Banks) :
    selectTicket (proposal u z true,proposal u z false) = chosen u z := by
  change (bestSide u z,side (proposal u z true,proposal u z false) (bestSide u z)) =
    (bestSide u z,proposal u z (bestSide u z))
  cases bestSide u z <;> rfl

theorem fixed_select : Fixed F selectTicket := by
  have g := fixed_precedes (F:=F) Fixed.left Fixed.right
  exact g.pair (fixed_side Fixed.var g)

theorem chosen_paid (l : Fixed F u) (g : Fixed F z) (w : ∀ i, Fits (u (x i)) (T i)) :
    Paid F x (fun i => chosen (u (x i)) (z (x i))) T := by
  have r (b : Bool) := offer_paid l.fst (fixed_side l.snd (Fixed.bit b)).fst
    (fixed_side g (Fixed.bit b)) (x:=x) (T:=T) (fun i => (w i).one) (fun i => (w i b).2)
  exact (((r true).pair (r false)).thenFixed fixed_select
    (fun i => (w i).one)).congr (fun i => select_eq _ _)

end

end

end NR53.Alarm
