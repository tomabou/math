import FastLDMI.Tier.Readings.Assign

/-! # Program for the fan application and the refreshed moment -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Readings
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance Chronology Pulse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}
  {χ : V → List V} {ds : List V} {T₀ : Agenda V}

structure Desk (V K : Type) where
  book : Booklet V K
  columns : V → List V
  cuts : Agenda V

def duplicate (v : Axis V) (r : V → V) (h i : V) :=
  tab v fun j => do
    let b ← equal v j h
    test b (fun _ => ref i) (fun _ => Pulse.read r j)

theorem duplicate_val (v : Axis V) (r : V → V) (h i : V) :
    (duplicate v r h i).val = Function.update r h i := by
  ext j
  simp only [duplicate,tab_val,bind_val,equal,test_val,decide_eq_true_eq,Pulse.read,ref_val]
  by_cases t : j = h
  · subst j;rw [if_pos rfl,Function.update_self]
  rw [if_neg t,Function.update_of_ne t]

theorem duplicate_time (v : Axis V) (r : V → V) (h i : V) :
    (duplicate v r h i).time ≤ 4+v.len*13 := by
  apply tab_le (n:=9)
  intro j
  simp only [bind_time,equal,test_time,ref_time,Pulse.read]
  split <;> decide

def refresh (v : Axis V) (e : Traverse.Entry V K) (b : Booklet V K) (χ : V → List V)
    (T : Agenda V) (i : V) (ds : List V) := do
  let m ← ref T.last
  let r ← ref m.rows
  let X ← ref b.matrix
  let f ← tab v (fresh e r X χ)
  let χ' ← tab v (entries v e χ)
  let h ← ref e.origin
  let u ← Pulse.put (X : V → V → K) i f
  let Y ← ref (Matrix.of u)
  let a ← ref b.axis
  let g ← Pulse.put a i h
  let k ← ref (Booklet.mk Y ds g)
  let y ← duplicate v r h i
  let d ← ref e.deck
  let p ← ref d.group
  let q ← ref d.q
  let j ← addCut T h p q y
  ref (Desk.mk k χ' j)

def value (v : Axis V) (e : Traverse.Entry V K) (b : Booklet V K) (χ : V → List V)
    (T : Agenda V) (i : V) (ds : List V) : Desk V K :=
  ⟨save b i e.origin ds (tab v (fresh e T.last.rows b.matrix χ)).val,
    expand χ e,final T e i⟩

theorem refresh_val (v : Axis V) (e : Traverse.Entry V K) (b : Booklet V K)
    (χ : V → List V) (T : Agenda V) (i : V) (ds : List V) :
    (refresh v e b χ T i ds).val = value v e b χ T i ds := by
  simp only [refresh,bind_val,ref_val,entries_val,duplicate_val]
  rfl

def refreshFee (n s : ℕ) (D : Finset V) := 90+n*85+D.card*((s+1)*56)

theorem refresh_time (v : Axis V) (e : Traverse.Entry V K) (b : Booklet V K)
    (χ : V → List V) (T : Agenda V) (i : V) (ds : List V) (w : ∀ j, (χ j).length ≤ s+1) :
    (refresh v e b χ T i ds).time ≤ refreshFee v.len s e.item.scope := by
  have a := tab_time v e.item.scope (fun j => fresh_time e T.last.rows b.matrix χ (w j))
  have z := tab_time v e.item.scope (fun j => entries_time v e χ (w j))
  have m := duplicate_time v T.last.rows e.origin i
  simp only [refreshFee,refresh,bind_time,ref_val,ref_time,Pulse.put,addCut,plus,Pulse.cons]
  linarith
end
end FastLDMI.Tier.Readings
