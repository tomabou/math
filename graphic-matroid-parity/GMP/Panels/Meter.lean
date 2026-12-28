import GMP.Panels.Step

/-!
# Actual charges of descending, retrying and exiting

A move from depth d to d' consumes one unit of
  2 * (pending count + color count) + d.
The allowance paid for each unit includes the indexed loop control.
A return of failure at the top retains its top-depth allowance.
-/

namespace GMP.Panels.Stack

open GMP.Cost Colors Dispatch

variable {S : Type} {n : ℕ} {q : Directory S}
  {B : Board (Fin n)} {u v : Front (Fin n)} {s t : Desk S} {a : Buffer}
  {x y i j : Fin n} {cap h d d' spent : ℕ} {C : Catalog q n}

def rate (C : Catalog q n) := 7 * C.price + 80

def fund (C : Catalog q n) (u : Front (Fin n)) (s : Desk S) :=
  potential C u s + rate C * (2*u.mass)

def meter (C : Catalog q n) (u : Front (Fin n)) (s : Desk S) (d : ℕ) :=
  fund C u s + rate C * d

theorem rate_pos (C : Catalog q n) : 80 ≤ rate C := Nat.le_add_left _ _

theorem meter_eq : meter C u s d = potential C u s + rate C * (2*u.mass+d) := by
  rw [meter,fund,Nat.mul_add,Nat.add_assoc]

theorem paid_step (cost : spent + potential C v t ≤ potential C u s + (7*C.price+59))
    (rank : 2*v.mass + d' < 2*u.mass + d) :
    spent + 13 + meter C v t d' ≤ meter C u s d := by
  rw [meter_eq,meter_eq]
  have drop := Nat.mul_le_mul_left (rate C) rank
  rw [Nat.mul_succ] at drop
  unfold rate at *
  omega

/-- A result either exhibits a route in the array, or rules out the
existence of a route for the original pair on the current board. -/
def Reports (B : Board (Fin n)) (x y : Fin n) (a : Buffer) (hit : Bool) : Prop :=
  if hit then ∃ xs, B.Route x y xs ∧ Stored a ((x,y)::xs)
  else ¬ B.Possible x y

/-- Terminal invariant, parameterized by the initial allowance. -/
def Done (B : Board (Fin n)) (C : Catalog q n) (x y : Fin n)
    (space : ℕ) (z : Run (Cursor S)) (budget : ℕ) : Prop :=
  ∃ v, Fits C v z.1.1.2 ∧ B.Accurate v ∧ z.1.2.size = space ∧
    Reports B x y z.1.2 z.1.1.1.2 ∧
    z.2 + meter C v z.1.1.2 (if z.1.1.1.2 then 0 else B.level x) ≤ budget

theorem Done.add {space next : ℕ} {z : Run (Cursor S)}
    (ok : Done B C x y space z cap) (paid : spent + cap ≤ next) :
    Done B C x y space (z.1,spent+z.2) next := by
  obtain ⟨w,g,acc,size,out,cost⟩ := ok
  refine ⟨w,g,acc,size,out,?_⟩
  dsimp only
  omega

theorem done_source (fit : Fits C u s) (acc : B.Accurate u) (ladder : Ladder B u a x y i j)
    (base : B.level i = 0) (f : ℕ) :
    Done B C x y a.size (cursor (B.level x) f 0 true s a,4)
      (meter C u s 0 + rate C) := by
  have leaf := acc.origins base (ladder.reach.level.symm.trans base) ladder.request
  refine ⟨u,fit,acc,rfl,ladder.stored leaf trivial,?_⟩
  change 4 + meter C u s 0 ≤ _
  have := rate_pos C
  omega

theorem done_stop (fit : Fits C v t) (ladder : Ladder B u a x y i j)
    (bad : B.Failed u v i j) (cost : spent + potential C v t ≤ potential C u s + (7*C.price+59))
    (atTop : B.level i = B.level x) (f : ℕ) :
    Done B C x y a.size (cursor (B.level x) f (B.level x) false t a,spent+10)
      (meter C u s (B.level x) + rate C) := by
  obtain ⟨rfl,rfl⟩ := ladder.root atTop
  have drop := bad.drop
  have bound := paid_step (d' := B.level i) (d := B.level i) cost (by omega)
  refine ⟨v,fit,bad.accurate,rfl,bad.miss,?_⟩
  change spent + 10 + meter C v t (B.level i) ≤ _
  omega

end GMP.Panels.Stack
