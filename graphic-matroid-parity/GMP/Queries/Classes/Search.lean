import GMP.Queries.Classes.Select

/-!
# A bounded loop through the allowed channels

The loop may issue a query only on an allowed channel. In particular
it does not inspect a same-shell term that a forced comparison has
excluded.
-/

namespace GMP.Queries.Classes

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item)
open Keys (Bit)

abbrev Lookup (R S : Type) := S × ℕ → Run (S × Maybe (Item R))
abbrev State (R S : Type) := (Query × Maybe R) × S

variable {R S : Type} {p : Lookup R S} {b j k c : ℕ} {s : S} {a : Maybe R}
  {g : Table R} {v : Multiset (Row ℕ)} {z : Ban} {ρ : Bool} {f : R → Bit}

def choose (x : Maybe R × Maybe (Item R)) : Run (Maybe R) :=
  branch (ret x.1.1) (fun _ => ret x.1) (fun _ => ret (x.2.1,x.2.2.2))

def inspect (p : Lookup R S) (j : ℕ) (x : State R S) : Run (State R S) :=
  Cost.bind (test (j,x.1.1)) fun u =>
  branch (ret u.1)
    (fun _ =>
      Cost.bind (frame p (x.1,x.2,u.2)) fun a =>
      Cost.bind (choose (a.1.2,a.2.2)) fun y => ret ((a.1.1,y),a.2.1))
    (fun _ => ret x)

def search (p : Lookup R S) (r : R) (x : S × Query) : Run (S × Maybe R) :=
  let w := loop x.2.1 (inspect p) ((x.2,(false,r)),x.1)
  ((w.1.2,w.1.1.2),w.2)

theorem choose_expr (e : Scalar Bit R) : Expr Bit (choose (R := R)) := by certify_cost

theorem inspect_checked (e : Scalar Bit R) (h : Checked Bit p) :
    Checked Bit (fun t : ℕ × State R S => inspect p t.1 t.2) := by
  certify_cost [test_checked,choose_expr e]

theorem search_checked (e : Scalar Bit R) (h : Checked Bit p) (r : R) :
    Checked Bit (search p r) := by
  have body := inspect_checked e h
  have q := Checked.loop (n := fun s : State R S => s.1.1.1) (.fst (.fst (.fst .arg))) body
  have m : Move Bit (fun x : S × Query => ((x.2,(false,r)),x.1)) := by certify_cost
  have n : Move Bit (fun y : State R S => (y.2,y.1.2)) := by certify_cost
  have z := Checked.input m (Checked.output q n)
  exact z

def portion (b : ℕ) (g : Table R) (v : Multiset (Row ℕ)) (k : ℕ) (z : Ban)
    (ρ : Bool) (f : R → Bit) (n : ℕ) (r : R) :=
  ∃ j < n, accepts z j ∧ Goal b g v k j (gate ρ j f) r

def Valid (p : Lookup R S) (b : ℕ) (g : Table R) (v : Multiset (Row ℕ)) (k : ℕ)
    (z : Ban) (ρ : Bool) (f : R → Bit) (s : S) (c : ℕ) :=
  ∀ j < 2*b, accepts z j →
    let r := p (s,k*(2*b)+j)
    r.1.1 = s ∧ Bridge.Hit (stock b g v) (Channels.Only (k*(2*b)+j) (gate ρ j f)) r.1.2 ∧ r.2 ≤ c

theorem union (l : Located (portion b g v k z ρ f j) a)
    {u : Maybe (Item R)} (ok : accepts z j)
    (h : Bridge.Hit (stock b g v) (Channels.Only (k*(2*b)+j) (gate ρ j f)) u) :
    Located (portion b g v k z ρ f (j+1)) (choose (a,u)).1 ∧ (choose (a,u)).2 = 1 := by
  have w := l.combine (hit_goal h)
  have r := w.congr (q := portion b g v k z ρ f (j+1)) (by
    intro x
    constructor
    · rintro (⟨i,hi,v⟩|g)
      · exact ⟨i,by omega,v⟩
      · exact ⟨j,by omega,ok,g⟩
    · rintro ⟨i,hi,e,q⟩
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|lt
      · exact .inr q
      · exact .inl ⟨i,lt,e,q⟩)
  cases e : a.1 <;> simp only [choose,branch,ret,e,Bool.false_eq_true,ite_false,ite_true] at r ⊢ <;>
    exact ⟨r,True.intro⟩

end GMP.Queries.Classes
