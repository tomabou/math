import NR15.Run.Delay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

variable {ok : S → Prop} {pad : Mem X}

variable {q : Tick S X Y} {pr : Print S X Y} {ds : List Y}

variable {f : X → Bool} {need : S → Bool} {blank : X} {nilY : Y}

variable {p₀ : Act S X}

structure Setting (S X Y : Type) where
  ok : S → Prop
  price : Y → ℝ
  good : Y → Prop
  label : Y → X
  cost : ℝ
  start : ℝ
  cap : ℕ

def Setting.safe (e : Setting S X Y) (u : S × ℕ) := e.ok u.1 ∧ u.2 ≤ e.cap
def Setting.meter (e : Setting S X Y) (ρ : ℝ) : Rates (S × ℕ) Y :=
  ⟨e.price,e.good,fun u => ((e.cap:ℝ)-u.2)*ρ,e.cost,e.start⟩

def release (pr : Print S X Y) : Print (S × ℕ) X Y :=
  fun a => pr ((a.1.1,a.1.2.1),a.2)

theorem pay_release (h : Bill F pr) : Bill F (release pr) := by
  apply Bill.uniform
  intro I a b T z
  have t := Paid.input (F:=F) (a:=a) (T:=T)
  exact ((t.fst.fst.pair t.fst.snd.fst).pair t.snd).seq (h.paid z)

variable {cmd : Command S X Y} {env : Setting S X Y}

structure Computed (cmd : Command S X Y) (e : Setting S X Y) (need : S → Bool) (ρ : ℝ)
    (s : S) (x : X) (u : S) (d : ℕ) (y : Y) (t : ℝ) : Prop where
  one : 1 ≤ t
  step : cmd (s,x) ((u,d),y) t
  within : e.ok u
  bound : d ≤ e.cap
  allowed : e.good y
  cost : t + e.price y ≤ e.cost + ((d:ℝ)+1-(pull (need s):ℝ))*ρ

structure Engine (p₀ : Act S X) (cmd : Command S X Y) (pr : Print S X Y)
    (need : S → Bool) (f : X → Bool) (blank : X) (nilY : Y) (e : Setting S X Y)
    (n B : ℕ) (K ρ : ℝ) : Prop where
  pos : 0 < B
  base : (B:ℝ) ≤ K
  fee : 0 ≤ ρ
  low : 1 ≤ e.start
  none : f blank = false ∧ e.good nilY ∧ e.label nilY = blank ∧ 1+e.price nilY ≤ e.cost
  cells : ∀ y, e.good y → 0 ≤ e.price y
  enough : e.cap * ρ + B*e.cost + e.start ≤ K
  first : n = 0 → ∀ s, e.ok s → need s = false
  future : ∀ s, e.ok s → ∀ x, pass need f ((s,0),x) ≠ true →
    ∃ u d y t, Computed cmd e need ρ s x u d y t
  ready : ∀ {s u r y d}, e.ok s → p₀ s r y u d → need s = r.isSome
  trueStep : ∀ {s u r z d}, e.ok s → p₀ s r z u d → ∀ x : X, (∀ y, r = some y → x = y) →
    (∀ y, r = some y → f y = true) →
    ∃ y t, Computed cmd e need ρ s x u d y t ∧ e.label y = z
  print : ∀ s, e.ok s → ∀ l, (∀ y ∈ l, e.good y) → List.length l = B →
    ∀ t, e.start + load e.price l ≤ t →
    ∃ out, Shows out (l.map e.label) ∧ ∀ d, Shows d l → pr ((B,s),d) out t

end Flow

end NR15.Run
