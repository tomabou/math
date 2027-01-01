import FastLDMI.Blocking.Pipe.Tier.ChordEdges

/-! # The mask of outstanding constraints -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}


variable {P : Finset I → Prop}

def Demand (g : Circuit I) (p : ℕ → Bool) (P : Finset I → Prop) :=
  ∀ i, i < g.length → p i = true → P (Circuit.eval g i)

theorem demand_cons :
    Demand (e::g) p P ↔ (p g.length = true → P (e.run (Circuit.eval g))) ∧ Demand g p P := by
  constructor
  · intro h
    constructor
    · intro r
      rw [← eval_high]
      exact h _ (Nat.lt_succ_self _) r
    intro i l v
    rw [← eval_low (e:=e) l]
    exact h _ (Nat.lt_succ_of_lt l) v
  rintro ⟨u,h⟩ i q w
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ q) with v|rfl
  · rw [eval_low v]; exact h i v w
  rw [eval_high]
  exact u w

def both (p : ℕ → Bool) (a b : ℕ) :=
  Function.update (Function.update p a true) b true

theorem both_at (p : ℕ → Bool) (a b i : ℕ) :
    both p a b i = true ↔ i = a ∨ i = b ∨ p i = true := by
  by_cases x : i = a
  · subst i;by_cases y : a = b <;> simp [both,Function.update_apply,y]
  by_cases y : i = b <;> simp [both,Function.update_apply,y,x]

theorem demand_both (x : a < g.length) (y : b < g.length) :
    Demand g (both p a b) P ↔
      P (Circuit.eval g a) ∧ P (Circuit.eval g b) ∧ Demand g p P := by
  constructor
  · intro d
    exact ⟨d _ x ((both_at ..).mpr (.inl rfl)), d _ y ((both_at ..).mpr (.inr (.inl rfl))),
      fun _ l h => d _ l ((both_at ..).mpr (.inr (.inr h)))⟩
  rintro ⟨u,v,t⟩ i l s
  rcases (both_at ..).mp s with rfl|rfl|h
  · exact u
  · exact v
  exact t i l h

def mark (p : ℕ → Bool) : List ℕ → Result (ℕ → Bool)
  | [] => ⟨p,readNode 0 + produce 1⟩
  | a::l =>
    let r := mark p l
    ⟨Function.update r.value a true,
      readNode 2 + callWith 2 + r.cost + store1 + produce 1⟩

theorem mark_at (p : ℕ → Bool) (l : List ℕ) (i : ℕ) :
    (mark p l).value i = true ↔ i ∈ l ∨ p i = true := by
  induction l with
  | nil => simp [mark]
  | cons a l ih =>
    by_cases e : i = a
    · subst a;simp [mark]
    simp only [mark,Function.update_of_ne e,ih,List.mem_cons,e,false_or]

theorem mark_cost (p : ℕ → Bool) (l : List ℕ) :
    (mark p l).cost ≤ 18*l.length+5 := by
  induction l with
  | nil => simp only [mark,List.length_nil];scalar_charges
  | cons a l ih => simp only [mark,List.length_cons];scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
