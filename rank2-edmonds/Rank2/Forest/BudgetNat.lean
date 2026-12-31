import Rank2.Forest.GroupTallies

/-! Exact arithmetic on discrete labels for the block restart policy.
Each count uses an explicit sum of tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace BudgetCode
open Bfs.Device
variable {A : Wire} {I K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {w v a b m : ℕ}
    {p q : Code A Index}

theorem numeral (g : Gauge K) (x : A K) (n : ℕ) :
    Meets ((Code.number n).run (height g) x) n 1 0 := ⟨rfl,le_rfl,le_rfl⟩

theorem plus (hp : Meets (p.run (height g) x) a w 0)
    (hq : Meets (q.run (height g) x) b v 0) :
    Meets ((Code.plus p q).run (height g) x) (a+b) (w+v+1) 0 := by
  simp only [Code.run,Run.bind,Run.step,Meets,hp.1,hq.1]
  exact ⟨by trivial,by have := hp.2.1; have := hq.2.1; omega,by
    have := hp.2.2; have := hq.2.2; omega⟩

theorem minus (hp : Meets (p.run (height g) x) a w 0)
    (hq : Meets (q.run (height g) x) b v 0) :
    Meets ((Code.minus p q).run (height g) x) (a-b) (w+v+1) 0 := by
  simp only [Code.run,Run.bind,Run.step,Meets,hp.1,hq.1]
  exact ⟨by trivial,by have := hp.2.1; have := hq.2.1; omega,by
    have := hp.2.2; have := hq.2.2; omega⟩

theorem le (hp : Meets (p.run (height g) x) a w 0)
    (hq : Meets (q.run (height g) x) b v 0) :
    Meets ((Code.le p q).run (height g) x) (decide (a ≤ b)) (w+v+1) 0 := by
  simp only [Code.run,Run.bind,Run.step,Meets,hp.1,hq.1]
  exact ⟨by trivial,by have := hp.2.1; have := hq.2.1; omega,by
    have := hp.2.2; have := hq.2.2; omega⟩

def scale (p : Code A Index) : ℕ → Code A Index
  | 0 => .number 0
  | k+1 => .plus (scale p k) p

theorem scaled (hp : Meets (p.run (height g) x) a w 0) (k : ℕ) :
    Meets ((scale p k).run (height g) x) (k*a) (k*(w+1)+1) 0 := by
  induction k with
  | zero => simpa [scale] using numeral g x 0
  | succ k ih =>
    rw [scale,Nat.succ_mul,Nat.succ_mul]
    exact (plus ih hp).weaken (by omega) le_rfl

def addList (t : I → Code A Index) : List I → Code A Index
  | [] => .number 0
  | i::l => .plus (t i) (addList t l)

theorem added {t : I → Code A Index} {f : I → ℕ}
    (ht : ∀ i, Meets ((t i).run (height g) x) (f i) w 0) (l : List I) :
    Meets ((addList t l).run (height g) x) (l.map f).sum (l.length*(w+1)+1) 0 := by
  induction l with
  | nil => simpa [addList] using numeral g x 0
  | cons i l ih =>
    rw [addList,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (plus (ht i) ih).weaken (by omega) le_rfl

def unit (p : Code A Flag) : Code A Index := .cond p (.number 1) (.number 0)

theorem unit_ok {p : Code A Flag} {b : Bool} (hp : Meets (p.run (height g) x) b w 0) :
    Meets ((unit p).run (height g) x) (Charge.unit b) (w+2) 0 := by
  exact choose_ok hp (numeral g x 1) (numeral g x 0)

variable [Fintype I]

def sum (t : I → Code A Index) : Code A Index := addList t Finset.univ.toList

theorem summed {t : I → Code A Index} {f : I → ℕ}
    (ht : ∀ i, Meets ((t i).run (height g) x) (f i) w 0) :
    Meets ((sum t).run (height g) x) (∑ i, f i) (Fintype.card I*(w+1)+1) 0 := by
  simpa only [sum,Finset.sum_map_toList,Finset.length_toList,Finset.card_univ] using
    added ht Finset.univ.toList

def tally (t : I → Code A Flag) : Code A Index := sum fun i => unit (t i)

theorem tallied {t : I → Code A Flag} {f : I → Bool}
    (ht : ∀ i, Meets ((t i).run (height g) x) (f i) w 0) :
    Meets ((tally t).run (height g) x) (Charge.number f) (Fintype.card I*(w+3)+1) 0 := by
  rw [← Charge.sum_unit]
  exact summed (t:=fun i => unit (t i)) (fun i => unit_ok (ht i))

def bits (f : I → Bool) : Code A Index := tally fun i => .flag (f i)

theorem bits_ok (g : Gauge K) (x : A K) (f : I → Bool) (h : Fintype.card I ≤ m) :
    Meets ((bits f).run (height g) x) (Charge.number f) (4*m+1) 0 := by
  have ht := tallied (t:=fun i => Code.flag (A:=A) (f i)) (f:=f) (g:=g) (x:=x)
    (w:=1) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  exact ht.weaken (by omega) le_rfl

def card (S : Finset I) : Code A Index := bits fun i => decide (i ∈ S)

theorem card_ok (g : Gauge K) (x : A K) (S : Finset I) (h : Fintype.card I ≤ m) :
    Meets ((card S).run (height g) x) S.card (4*m+1) 0 := by
  have he : Charge.number (fun i => decide (i ∈ S)) = S.card := by
    simp [Charge.number]
  rw [←he]
  exact bits_ok g x _ h

end BudgetCode
end Rank2.Forest
