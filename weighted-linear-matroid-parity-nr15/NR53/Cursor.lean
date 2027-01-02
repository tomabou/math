import NR53.Guard
import UMP.HIRoundMeter

/-! Charging nested searches in the original code language. Only
the raw data Y is passed between steps. A count of live slots and
a monotone account record the progress of a mathematical state. -/
set_option autoImplicit false
namespace NR53.Cursor
open Finset UMP.HI
variable {F X Y S V : Type} [Field F] [DecidableEq F]

section

structure Task (S V Y : Type) where
  current : S → Y → Prop
  found : S → ℕ → V → V → Y → Prop
  sizes : S → ℕ → ℕ
  account : S → ℕ
  rate : ℕ
  pos : 1 ≤ rate

structure Part (F X Y : Type) where
  code : Code F (X × Y) Y
  factor : ℕ

namespace Task
variable (D : Task S V Y)

def Represents : Result S V → Y → Prop
  | .done s => D.current s
  | .hit s k u v => D.found s k u v

def After (s t : S) := D.sizes s ≤ D.sizes t ∧ D.account s ≤ D.account t

def cost (s t : S) (work : ℕ) :=
  D.rate*work + (D.account t - D.account s)

def OK (s : S) (z : Result S V) (c : ℕ) (work : S → ℕ) (result : Y × ℕ) : Prop :=
  D.Represents z result.1 ∧ D.After s z.state ∧
    result.2 ≤ c*D.cost s z.state (work z.state)

def Runs (p : Part F X Y) (a : X) (s : S) (z : Result S V) (work : S → ℕ) :=
  ∀ y, D.current s y → D.OK s z p.factor work (p.code.run (a,y))

theorem same (s : S) : D.After s s := ⟨le_rfl,le_rfl⟩

variable {D} {s t u : S} {i j k : ℕ}

theorem After.trans (h : D.After s t) (g : D.After t u) : D.After s u :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem positive (D : Task S V Y) (s t : S) {w : ℕ} (p : 1 ≤ w) : 1 ≤ D.cost s t w :=
  (show 1 ≤ D.rate*w from Nat.mul_pos D.pos p).trans (Nat.le_add_right _ _)

theorem add_cost (h : D.After s t) (g : D.After t u) (p : i+j ≤ k) :
    D.cost s t i + D.cost t u j ≤ D.cost s u k := by
  unfold cost
  have e := Nat.mul_le_mul_left D.rate p
  rw [Nat.mul_add] at e
  have := h.2; have := g.2
  omega

end Task

end

/-! Guarding an ascending scan without revisiting the skipped suffix. -/
section

structure Quick (F X Y : Type) [Field F] [DecidableEq F] where
  code : Code F X Y
  ceiling : ℕ
  time : ∀ x, (code.run x).2 ≤ ceiling

def Quick.val (f : Quick F X Y) (x : X) := (f.code.run x).1

theorem quick {f : X → Y} (h : Fixed F f) :
    ∃ p : Quick F X Y, ∀ x, p.val x = f x := by
  obtain ⟨c,p,u⟩ := h
  exact ⟨⟨p,c,fun x => (u x).2⟩,fun x => (u x).1⟩

abbrev Point (X Y : Type) := (X × ℕ) × Y

namespace Part

variable (b : Part F (X × ℕ) Y) (g : Quick F (Point X Y) Bool) (n : Quick F X ℕ)

def advance : Code F (Point X Y) (Point X Y) :=
  .pair (.seq .fst (.pair .fst (.seq (.pair .snd (.num 1)) .inc))) b.code

def loop : Part F X Y where
  code := .seq (.pair (.pair (.pair .fst (.num 0)) .snd) (.seq .fst n.code))
    (.seq (Guard.code g.code b.advance) .snd)
  factor := b.factor + (g.ceiling+9) + (n.ceiling+1)

def walk (a : X) (i k : ℕ) (y : Y) : Y × ℕ :=
  let z := (Guard.code g.code b.advance).run (((a,i),y),k)
  (z.1.2,z.2)

variable (a : X) (i k : ℕ) (y : Y)

theorem initial : (b.loop g n).code.run (a,y) =
    ((b.walk g a 0 (n.val a) y).1,1+(n.code.run a).2+(b.walk g a 0 (n.val a) y).2) := by
  simp [loop,walk,Quick.val,Code.run]

theorem walk_zero : b.walk g a i 0 y = (y,1) := rfl

theorem walk_stop (h : g.val ((a,i),y) = false) :
    b.walk g a i (k+1) y = (y,(g.code.run ((a,i),y)).2+5) := by
  unfold walk; rw [Guard.stop _ _ _ _ h]

theorem walk_step (h : g.val ((a,i),y) = true) :
    b.walk g a i (k+1) y =
      let r := b.code.run ((a,i),y)
      let t := b.walk g a (i+1) k r.1
      (t.1,(g.code.run ((a,i),y)).2+9+r.2+t.2) := by
  have w : b.advance.run ((a,i),y) =
      (((a,i+1),(b.code.run ((a,i),y)).1),2+(b.code.run ((a,i),y)).2) := rfl
  unfold walk
  rw [Guard.go _ _ _ _ h,w]
  dsimp only
  congr 1
  omega

end Part

end

/-! Sequential composition with a test for an earlier hit. -/
section
variable {D : Task S V Y} {a : X} {s : S} {z : Result S V}
  {p q : Part F X Y} {g : Quick F Y Bool} {u v : S → ℕ}

structure Live (D : Task S V Y) (g : Quick F Y Bool) : Prop where
  ready : ∀ s y, D.current s y → g.val y = true
  stop : ∀ s k i j y, D.found s k i j y → g.val y = false

def Part.chain (p q : Part F X Y) (g : Quick F Y Bool) : Part F X Y where
  code := .seq (.pair .fst p.code) (.branch (.seq .snd g.code) q.code .snd)
  factor := p.factor+q.factor+(g.ceiling+1)

theorem Part.then_eq {a : X} {y : Y}
    (e : g.val (p.code.run (a,y)).1 = true) :
    (p.chain q g).code.run (a,y) =
    let r := p.code.run (a,y)
    let t := q.code.run (a,r.1)
    (t.1,r.2+((g.code.run r.1).2+1+t.2)) := by
  change (g.code.run _).1 = true at e
  simp [chain,Code.run,e]

theorem Part.skip_eq {a : X} {y : Y}
    (e : g.val (p.code.run (a,y)).1 = false) :
    (p.chain q g).code.run (a,y) =
    let r := p.code.run (a,y)
    (r.1,r.2+((g.code.run r.1).2+1)) := by
  change (g.code.run _).1 = false at e
  simp [chain,Code.run,e]

theorem Task.cost_le {s t : S} {i j : ℕ} (D : Task S V Y) (h : i ≤ j) :
    D.cost s t i ≤ D.cost s t j :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem chain_bound {c d e i j k a b t : ℕ}
    (p : a ≤ c*i) (q : b ≤ d*j) (g : t ≤ e) (u : 1 ≤ k) (h : i+j ≤ k) :
    a+(t+b) ≤ (c+d+e)*k := by
  rw [Nat.add_mul,Nat.add_mul]
  have ha := p.trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ _) h))
  have hb := q.trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_left _ _) h))
  have he := Nat.mul_le_mul_left e u
  rw [Nat.mul_one] at he
  omega

theorem Task.Runs.chain {f : S → Result S V} (x : Live D g)
    (m : ∀ t r, D.After t r → u t ≤ u r)
    (lo : ∀ t, 1 ≤ u t)
    (first : D.Runs p a s z u)
    (second : ∀ t, z = .done t → D.Runs q a t (f t) v) :
    D.Runs (p.chain q g) a s (z.next f) (fun t => u t+v t) := by
  intro y r
  obtain ⟨h,l,b⟩ := first y r
  have t := Nat.add_le_add_right (g.time (p.code.run (a,y)).1) 1
  cases z with
  | done z =>
    rw [Part.then_eq (x.ready z _ h)]
    obtain ⟨w,d,e⟩ := second z rfl _ h
    have m' := add_cost l d (Nat.add_le_add_right (m _ _ d) (v (f z).state))
    exact ⟨w,l.trans d,chain_bound b e t (D.positive _ _
      ((lo (f z).state).trans (Nat.le_add_right _ _))) m'⟩
  | hit z k i j =>
    rw [Part.skip_eq (x.stop _ _ _ _ _ h)]
    refine ⟨h,l,?_⟩
    have u' := D.positive s z ((lo z).trans (Nat.le_add_right _ (v z)))
    have h' := chain_bound b (show 0 ≤ q.factor*0 from Nat.zero_le _) t u'
      (by rw [Nat.add_zero]; exact D.cost_le (Nat.le_add_right _ _))
    rw [Nat.add_zero] at h'
    exact h'

end

end NR53.Cursor
