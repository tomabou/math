import GMP.Queries.Ranks.Service

/-!
# Converting the geometric routines into calendar instructions
-/

namespace GMP.Queries.Ranks

open GMP.Cost GMP.Structures
open Levels Channels
open Anchor (Item Tuple tokens Within)
open Keys (Bit)

variable {R E V : Type} {d b c t L h : ℕ} {v : Kind}
open GMP.Panels.Dispatch (Request)
open GMP.Structures.Generation (WithState)
variable {a h' k : ℕ}
open Schedule (Picture ViewAt Relevant packet atOpen)
open Port (result)
variable {e g : ℕ} {u u' : V} {y : E} {s : Frame} {i j : ℕ}
  {x : Item R} {D : Schedule.Packet} {r : Request} {P : Item R → Prop}
  {p : Port R E v.d b} {q : Picture R V v} {value : Item R → Bit} {z z' : Env E}
  {f : R → Bit}

def cost (p : Port R E d b) (live : Port R E e g) (h : ℕ) :=
  p.rate h+live.fee h+4

def routines (v : Kind) (blank : R) (scalar : Scalar Bit R)
    (p : Port R E d b) (live : Port R E e g) : Schedule.Routines R (Env E) d b :=
  ⟨blank,clock,shift,live.reader,p.label v,p.prior,p.cut,p.key,cost p live,
    (p.poly.add live.fee_poly).add (Poly.const 4),scalar,clock_expr,shift_checked,
    live.reader_checked,p.label_checked v,p.prior_checked,p.cut_checked,p.key_checked⟩

variable {live : Port R E e g} {blank : R} {scalar : Scalar Bit R}

theorem old (a : Ready p q s L h t u y P) (ar : s.k = Bounds.arity) :
    ∃ f : ℕ → ℕ → ℕ,
      (∀ j < s.C, ∀ l < s.K v,
        result (p.prior (pack D t c r y,j,l)) (pack D t c r y) (f j l) (cost p live h) ∧
        f j l < L) ∧ ∀ j i, q.cuts u (atOpen v t) j i → j < s.C ∧ ∃ l < s.K v, f j l = i := by
  by_cases eq : v = .upper
  · subst v
    let k := Bounds.arity
    have pos : 0 < k := by decide
    have up : s.K .upper = s.T*k := by rw [Frame.K,ar]
    obtain ⟨hit,cover⟩ := a.past rfl
    refine ⟨fun j l => (p.mark (y,0,l/k,j,l%k)).1.2,?_,?_⟩
    · intro j hj l hl
      rw [up] at hl
      have idx := (Nat.div_lt_iff_lt_mul pos).mpr hl
      have nxt : l%k < s.k := ar ▸ Nat.mod_lt l pos
      obtain ⟨z,time,fit⟩ := hit _ idx _ hj _ nxt
      have ok := Port.prior_result (p := p) (y := y) (D := D)
        (t := t) (c := c) (r := r) (i := l) (j := j)
        (z := (p.mark (y,0,l/k,j,l%k)).1.2) (k := p.rate h) ⟨Prod.ext z rfl,time⟩
      exact ⟨⟨ok.1,ok.2.trans (by unfold cost; omega)⟩,fit⟩
    · intro j i ok
      obtain ⟨hj,m,hm,n,hn,r⟩ := cover _ _ ok
      rw [ar] at hn
      rw [up]
      have lt : m*k+n < s.T*k := calc
        m*k+n < (m+1)*k := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hn _
        _ ≤ _ := Nat.mul_le_mul_right k hm
      refine ⟨hj,m*k+n,lt,?_⟩
      dsimp only
      rw [Nat.mul_comm m,Nat.mul_add_div pos,Nat.div_eq_of_lt hn,Nat.add_zero,
        Nat.mul_add_mod,Nat.mod_eq_of_lt hn]
      exact r
  · have empty : s.K v = 0 := by cases v <;> first | rfl | contradiction
    rw [empty,Schedule.opened eq]
    exact ⟨fun _ _ => 0,by simp,fun j i f => (a.clear eq j i f).elim⟩

theorem uniform (a : Ready p q s L h t u y P) :
    Leaf.Produces (routines v blank scalar p live).label (pack D t c r y)
      (q.label u (atOpen v t)) (cost p live h) := by
  intro i
  have k := Port.label_result (D := D) (c := c) (r := r) (a.row i)
  exact ⟨k.1,k.2.trans (by unfold cost; omega)⟩

theorem first (a : Ready p q s L h t u y P) (ar : s.k = Bounds.arity) :
    Schedule.AtStart (routines v blank scalar p live) q s L h u
      (pack D t c r y) (atOpen v t) P := by
  obtain ⟨f,hit,cover⟩ := old (live := live) (D := D) (c := c) (r := r) a ar
  exact ⟨fun i _ => uniform (blank := blank) (scalar := scalar) (live := live) a i,
    f,fun j hj l hl => ⟨(hit j hj l hl).1.1,(hit j hj l hl).1.2,(hit j hj l hl).2⟩,cover⟩

end GMP.Queries.Ranks
