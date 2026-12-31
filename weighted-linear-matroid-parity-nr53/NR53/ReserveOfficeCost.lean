import NR53.ReserveRunCost
import NR53.ReserveSettle
import NR53.ReserveOffice

/-! Tabulation and contraction together use at most a constant times the list length plus one, times the depth bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t l h : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}

structure Charge (K : I → ℕ) (D : I → Ids) (T : I → ℝ) : Prop where
  pos : ∀ i, 1 ≤ K i
  bound : ∀ i, (((D i).1:ℝ)+1)*K i ≤ T i

namespace Charge
variable (e : Charge K D T)
include e

theorem floor : Budget (fun i => (K i:ℝ)) := fun i => by
  dsimp only; exact_mod_cast e.pos i

theorem height (i : I) : (K i:ℝ) ≤ T i :=
  by apply le_trans _ (e.bound i); exact le_mul_of_one_le_left (by positivity) (by simp)

theorem time : Budget T := fun i => (e.floor i).trans (e.height i)

theorem length (i : I) : ((D i).1:ℝ) * K i ≤ T i :=
  by apply le_trans _ (e.bound i); gcongr; simp

theorem count (i : I) : ((D i).1:ℝ) ≤ T i :=
  by apply le_trans _ (e.length i); exact le_mul_of_one_le_right (by positivity) (e.floor i)

theorem weld_cost (b : Paid F x B T) (r : Paid F x R T)
    (u : Paid F x K T) (j : Paid F x J T) (d : Paid F x D T) :
    Paid F x (fun l => weld (B l) (R l) (K l) (J l) (D l)) T := by
  have t := e.time
  have a := (b.snd.fst.pair j).thenFixed (Fixed.left.get Fixed.right) t
  have w := (r.fst.pair (u.pair (a.pair (paid_tabs b d t e.count)))).seq
    (Union.paid_many (fun i => (R i).1) K (fun i => (B i).2.1 (J i)) (fun i => hubs (B i) (D i)) t e.pos e.length)
  exact (r.pair (w.pair (paid_key b r u j t e.height))).thenFixed
    (fixed_retitle Fixed.left Fixed.right.fst Fixed.right.snd) t

end Charge

end

/-! Both scans share the cost lemma for a scalar statistic read from the current header. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l h : ℕ}
open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
namespace Charge
variable (e : Charge K D T) (b : Paid F x B T) (r : Paid F x R T)
  (u : Paid F x K T) (d : Paid F x D T)

section

include e b r u d

theorem stat {f : Header × ℕ → ℕ} (p : Paid F x P T) (v : Fixed F f) :
    Paid F x (fun l => sweep (D l)
      (fun j => f (header (B l) (R l) (K l) (j-1),P l))) T := by
  apply (b.pair (r.pair (u.pair (p.pair d)))).seq
  apply paid_sweep (x:=fun l => (B l,R l,K l,P l,D l))
    (f:=fun l j => f (header (B l) (R l) (K l) (j-1),P l))
    e.time e.floor Paid.input.snd.snd.snd.snd e.length
  have h : Budget (fun j : I × ℕ => (K j.1:ℝ)) := fun j => e.floor j.1
  have a := Paid.input (F:=F) (T:=fun j : I × ℕ => (K j.1:ℝ))
    (a:=fun j : I × ℕ => ((B j.1,R j.1,K j.1,P j.1,D j.1),j.2))
  have w := paid_header a.fst.fst a.fst.snd.fst a.fst.snd.snd.fst
    (a.snd.thenFixed (Fixed.var.dec (.num 1)) h) h (fun _ => le_rfl)
  exact (w.pair a.fst.snd.snd.snd.fst).thenFixed v h

theorem winner_cost :
    Paid F x (fun l => winner (B l) (R l) (K l) (D l)) T :=
  (e.stat b r u d u Fixed.left.snd.fst).fst.snd.thenFixed
    (Fixed.var.dec (.num 1)) e.time

theorem multiple_cost (p : Paid F x P T) :
    Paid F x (fun l => multiple (B l) (R l) (K l) (P l) (D l)) T := by
  have v : Fixed F (fun w : Header × ℕ => if w.1.1 = w.2 then 0 else 1) :=
    .by_test (Fixed.left.fst.eq Fixed.right) (.num 0) (.num 1)
  exact (e.stat b r u d p v).fst.fst.thenFixed (Fixed.var.eq (.num 0)).neg e.time

end

/-! The full directory update is charged, including both scans, all root searches and every union. -/
section

include e b r u d

theorem promote_cost (y : Paid F x Y T) :
    Paid F x (fun l => promote (B l) (R l) (K l) (Y l) (D l)) T :=
  ((e.multiple_cost b r u d y.snd.fst).pair y.snd.snd).thenFixed
    (Fixed.left.either Fixed.right.isZero.neg) e.time

theorem settle_cost (y : Paid F x Y T) :
    Paid F x (fun l => settle (B l) (R l) (K l) (Y l) (D l)) T := by
  have g := e.promote_cost b r u d y
  have w := e.weld_cost b r u (e.winner_cost b r u d) d
  exact Paid.choose e.time g (w.pull Subtype.val) (r.pull Subtype.val)

end

end Charge
end

/-! The tables are initially empty. A pressure step needs only logarithmic work regardless of the number of registered neighbors. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}

theorem fixed_initial (b : Fixed F x₁) : Fixed F (fun x => initial (x₁ x)) :=
  (fixed_startLog b).pair fixed_clear

theorem fixed_activate (z : Fixed F z₁) (i : Fixed F i₁) (t : Fixed F k₁) :
    Fixed F (fun x => activate (z₁ x) (i₁ x) (k₁ x)) :=
  z.fst.pair (fixed_openAt z.fst.fst.fst z.snd i t)

variable (z : Paid F x Z T) (u : Paid F x K T) (a : Paid F x N T)
  (t₀ : Budget T) (e : ∀ i, (K i:ℝ) ≤ T i)
include z u a t₀ e

theorem paid_card :
    Paid F x (fun i => card (Z i) (K i) (N i)) T :=
  paid_header z.fst.fst.fst z.snd u a t₀ e

theorem paid_boss :
    Paid F x (fun i => boss (Z i) (K i) (N i)) T :=
  (z.fst.pair (paid_card z u a t₀ e).snd.fst).thenFixed
    (fixed_parent_id Fixed.left Fixed.right) t₀

theorem paid_climb :
    Paid F x (fun i => climb (Z i) (K i) (N i)) T :=
  z.fst.pair (paid_pull z.fst.fst.fst z.snd u a
    ((paid_boss z u a t₀ e).thenFixed (Fixed.var.dec (.num 1)) t₀) t₀ e)

theorem paid_corrected :
    Paid F x (fun i => corrected (Z i) (K i) (N i)) T := by
  have b := paid_boss z u a t₀ e
  have c := (paid_card z u a t₀ e).fst
  exact (z.fst.fst.pair (a.pair (b.pair c))).thenFixed
    (fixed_adjust Fixed.left Fixed.right.fst Fixed.right.snd.fst Fixed.right.snd.snd) t₀

end

end NR53.Reserve
