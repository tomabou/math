import NR53.ReserveBeat
import NR53.ReserveAllowance

/-! Implementation of the branch between activation and posting. All operations on the chosen branch, including the permit test, are paid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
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
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}
variable {c₂ : X → Config F} {r₂ s₂ : X → Mem ℕ} {A₁ A₂ : I → Mem ℕ}
variable {v₂ v₃ : X → Pin} {h₂ : X → Inbox} {e₂ : X → Reserve.Event}
  {H₁ H₂ : I → Inbox} {E₁ : I → Reserve.Event} {S₃ : I → Pin}
variable {J₁ J₂ : I → Shelf} {B₁ : I → Bool} {v₄ : X → Shelf} {l₂ : X → ℕ}
variable {Y₁ Y₂ : I → Sides} {v₅ : X → Sides} {b₂ : X → Bool}
variable {V₁ V₂ : I → Foyer F} {f₃ : X → Foyer F}

theorem fixed_busy (q : Fixed F f₃) : Fixed F (fun x => busy (f₃ x)) :=
  ((q.fst.snd.fst.fst.eq (.num 0)).both (q.snd.fst.fst.fst.eq (.num 0))).neg

theorem paid_after (c : ∀ i, Choose (P i) (V₁ i).1 (W' i) (L i))
    (p : Paid F x P T) (r : Paid F x A₁ T) (v : Paid F x V₁ T)
    (b : ∀ i, 1 ≤ (P i).1.2.2.2)
    (g : ∀ i, ((L i + extraSide (P i) (V₁ i):ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => (W' i,signalAfter (P i) (A₁ i) (V₁ i) (W' i))) T := by
  have m i := le_trans (Nat.cast_le.mpr (Nat.le_add_right ..)) (g i)
  have h : Budget T := fun i => le_trans (by exact_mod_cast (c i).positive) (m i)
  have u := paid_choice c p v.fst b m
  refine u.pair ?_
  apply Paid.split h (paid_permit p v.fst (fun i => (Nat.cast_le.mpr (c i).lower).trans (m i)))
  · let S := {i // permit (V₁ i).1 (P i) = true}
    let f := fun a : S => a.val
    have y := v.fst.thenFixed (fixed_target Fixed.var) h
    have a : ∀ i : S, (sideWork (P i).1 (V₁ i).2.2 (target (V₁ i).1):ℝ) ≤ T i := by
      intro i
      apply le_trans _ (g i)
      rw [extraSide,ite_eq_left i.property]
      exact Nat.cast_le.mpr (Nat.le_add_left ..)
    have d : ∀ i : S, (degree (W' i).1.2 (target (V₁ i).1+1):ℝ) ≤ T i := by
      intro i
      exact le_trans (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        ((c i).degree_cost i.property))) (m i)
    exact (paid_signals (u.pull f) (p.pull f) (r.pull f) (y.pull f) (v.snd.fst.pull f)
      (v.snd.snd.pull f) (fun i => h i) a d).congr (fun i =>
        (ite_eq_left i.property).symm)
  exact (v.snd.pull Subtype.val).congr (fun i => (ite_eq_right i.property).symm)

theorem paid_beat (d : ∀ i, Beat (P i) (A₁ i) (V₁ i) (V₂ i) (L i))
    (p : Paid F x P T) (r : Paid F x A₁ T) (v : Paid F x V₁ T)
    (b : ∀ i, 1 ≤ (P i).1.2.2.2) (g : ∀ i, (L i:ℝ) ≤ T i) :
    Paid F x V₂ T := by
  have h : Budget T := fun i => le_trans (by exact_mod_cast (d i).positive) (g i)
  apply Paid.split h (v.fst.snd.fst.fst.thenFixed (Fixed.var.eq (.num 0)) h)
  · let S := {i // decide ((V₁ i).1.2.1.1 = 0) = true}
    let f := fun a : S => a.val
    have y (i : S) :
      0 < (V₁ i).2.1.1.1 ∧ V₂ i = wakeFront (P i) (V₁ i) ∧ L i = (P i).1.2.2.2+1 := by
      simpa only [Beat,ite_eq_left (of_decide_eq_true i.property)] using d i
    have l (i : S) : ((P i).1.2.2.2:ℝ) ≤ T i :=
      le_trans (Nat.cast_le.mpr (by rw [(y i).2.2];exact Nat.le_succ _)) (g i)
    have m := paid_ring (v.fst.pull f) (p.fst.snd.snd.snd.pull f)
      (v.snd.fst.pull f) (fun i => h i) l
    exact (m.pair (((v.snd.fst.thenFixed (fixed_later Fixed.var) h).pair
      v.snd.snd).pull f)).congr (fun i => (y i).2.1.symm)
  · let S := {i // decide ((V₁ i).1.2.1.1 = 0) ≠ true}
    let f := fun a : S => a.val
    have y (i : S) : ∃ k, Choose (P i) (V₁ i).1 (V₂ i).1 k ∧
        (V₂ i).2 = signalAfter (P i) (A₁ i) (V₁ i) (V₂ i).1 ∧
        L i = k + extraSide (P i) (V₁ i) := by
      simpa only [Beat,ite_eq_right (mt decide_eq_true i.property)] using d i
    choose k a s l using y
    exact (paid_after (W':=fun i : S => (V₂ i).1) a (p.pull f) (r.pull f) (v.pull f)
      (fun i => b i) (fun i => by rw [← l i];exact g i)).congr
        (fun i => Prod.ext rfl (s i).symm)

/-! A single bounded while loop implements all agenda decisions. The supplied limit controls termination but is never charged as an iteration count. -/
section

structure PaceTask (F : Type) [Field F] [DecidableEq F] where
  p : Policy F
  r : Mem ℕ
  w : Foyer F
  y : Foyer F
  len : ℕ
  cost : ℕ
  ok : Pace p r w y len cost
  depth : 1 ≤ p.1.2.2.2

namespace PaceTask
def input (a : PaceTask F) := ((a.p,a.r),a.w)
def output (a : PaceTask F) := ((a.p,a.r),a.y)
def test (a : PaceTask F) := busy a.w
def advance (a b : PaceTask F) (k : ℕ) := (b.p,b.r) = (a.p,a.r) ∧ Beat a.p a.r a.w b.w k

theorem paid :
    Paid F (fun j : Σ a : PaceTask F, {n : ℕ // a.len ≤ n} => (input j.1,j.2.val))
      (fun j => output j.1) (fun j => (j.1.cost:ℝ)+1) := by
  refine Paid.whileCost (test:=test) advance ?_ ?_ (fixed_busy Fixed.right) (fun _ => rfl) ?_
  · exact fun a h => Prod.ext rfl (a.ok.start h)
  · rintro ⟨a,h⟩
    obtain ⟨w,k,l,r,g,t,y⟩ := a.ok.next h
    exact ⟨⟨a.p,a.r,w,a.y,a.len-1,k,g,a.depth⟩,l,⟨rfl,r⟩,r.positive,
      Nat.sub_lt y Nat.one_pos,rfl,le_of_eq t.symm⟩
  · intro J u v c h
    have q := Paid.input (F:=F) (a:=fun j => input (u j)) (T:=fun j => (c j:ℝ))
    have z := paid_beat (fun j => (h j).2) q.fst.fst q.fst.snd q.snd
      (fun j => (u j).depth) (fun j => le_rfl)
    exact (q.fst.pair z).congr fun j => Prod.ext (h j).1.symm rfl

end PaceTask

theorem paid_pace {r : I → ℕ} (g : ∀ i, Pace (P i) (A₁ i) (V₁ i) (V₂ i) (r i) (L i))
    (e : ∀ i, 1 ≤ (P i).1.2.2.2) (h : ∀ i, r i ≤ N i) :
    Paid F (fun i => (((P i,A₁ i),V₁ i),N i)) V₂ (fun i => (L i:ℝ)+1) :=
  (PaceTask.paid.pull (fun i => ⟨⟨P i,A₁ i,V₁ i,V₂ i,r i,L i,g i,e i⟩,N i,h i⟩)).snd

end

/-! The public loop counter is computed from sizes and stack lengths. It does not depend on future events, mathematical ranks, or the amortized potential. -/
def counter (p : Policy F) (d : ℕ) (y : Foyer F) :=
  let n := p.1.2.2.1
  let b := p.1.2.2.2+1
  2*fuel p d y.1 + (y.2.1.1.1*b + sideLen y.2.2*b) + 2*(3*n*n*b)

def EmptyBoth (p : Policy F) (r : Mem ℕ) (d : ℕ) (u v : Foyer F) (t : ℕ) :=
  ∃ l, Pace p r u v l t ∧ l ≤ counter p d u

theorem fixed_counter (p : Fixed F p₂) (d : Fixed F i₁) (w : Fixed F f₃) :
    Fixed F (fun i => counter (p₂ i) (i₁ i) (f₃ i)) := by
  have n := p.fst.snd.snd.fst
  have k := p.fst.snd.snd.snd.inc (.num 1)
  have h := (w.snd.fst.fst.fst.times k).inc
    ((w.snd.snd.fst.fst.fst.inc w.snd.snd.snd.fst.fst).times k)
  exact (((Fixed.num 2).times (fixed_fuel p d w.fst)).inc h).inc
    ((Fixed.num 2).times ((((Fixed.num 3).times n).times n).times k))

theorem paid_emptyBoth (g : ∀ i, EmptyBoth (P i) (A₁ i) (N i) (V₁ i) (V₂ i) (L i))
    (e : ∀ i, 1 ≤ (P i).1.2.2.2)
    (p : Paid F x P T) (r : Paid F x A₁ T) (d : Paid F x N T) (v : Paid F x V₁ T)
    (b : ∀ i, (L i:ℝ)+1 ≤ T i) : Paid F x V₂ T := by
  have u : Budget T := fun i => le_trans (by simp) (b i)
  choose l h t using g
  have q := (p.pair (d.pair v)).thenFixed
    (fixed_counter Fixed.left Fixed.right.fst Fixed.right.snd) u
  exact (((p.pair r).pair v).pair q).seq ((paid_pace h e t).mono b)

end NR53.Reserve
