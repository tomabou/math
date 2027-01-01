import FastLDMI.Resin.Code

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Resin
open Global.Finder Jet
noncomputable section

variable {V K : Type} [Field K] {i j h k : V} {x : V → K}
    {s : Slots V} {q : V → ℤ} {J : List V} {u : Record V K}
    {l m n a b : ℕ} {z y : Rod V K} {D E : List (Rod V K)}

variable {O : Layout V K} {e : Note V K} {W T : List (Note V K)}
    {R S : (V → K) → Prop}

variable {r t : Tip K} {ξ : ℕ → K}

variable {v : Link O R S e a b} {g : Trail O S b W}
    {w : Ready O W D} {y₀ : Holds O R a r}
    {before : ∀ i, e.arm = some i → ∀ j, Has W j → O.slots.height j < O.slots.height i}

variable [DecidableEq V] [DecidableEq K]
    {p : e.arm = some i} {l₀ : r.factor ≠ 0}
    {c : tint O} {j₀ : e.coeff ≠ 0}

variable {d : Axis V}


open Pulse

def row (i j : V) (k : ℕ) (w : V → K) := do
  let v ← Pulse.join i j
  let u ← Pulse.join k w
  ref (Rod.mk v.1 v.2 u.1 u.2)

def new (d : Axis V) (i : V) (k : ℕ) (x : K) (D : List (Rod V K)) := do
  let w ← Pulse.tab d (fun _ => ref (0 : K))
  let c ← Pulse.put w i x
  let z ← row i i k c
  Pulse.cons z D

def weld (d : Axis V) (i : V) (e : Note V K) (r : Tip K) (D : List (Rod V K)) := do
  let x ← factor e r
  let k ← ref r.key
  inspect D (fun _ => new d i k x []) fun z E => do
    let l ← ref z.key
    let b ← Pulse.xor (← Pulse.lt l k) (← Pulse.lt k l)
    test b (fun _ => new d i k x D) (fun _ => do
      let w ← ref z.coeff
      let j ← ref z.stop
      let c ← Pulse.put w i x
      let z' ← row i j k c
      Pulse.cons z' E)

theorem compare (a b : ℕ) :
    (Pulse.xor (decide (a < b)) (decide (b < a))).val ↔ a ≠ b := by
  simp only [Pulse.xor,decide_eq_true_eq];by_cases h : a<b <;>
    by_cases k : b<a <;> simp [h,k] <;> omega

theorem weld_val : (weld d i e r D).val = add i e r D := by
  cases D with
  | nil => simp only [weld,bind_val,factor_val,ref_val,inspect];rfl
  | cons z D =>
    simp only [weld,bind_val,ref_val,inspect,factor_val,lt,test_val,Resin.compare,add]
    by_cases a : z.key = r.key <;> simp only [a,ne_eq,not_true_eq_false,if_true,if_false,
      not_false_eq_true] <;> rfl

def budget (d : Axis V) (D : List (Rod V K)) := (4+d.len*5)*D.length

theorem new_le {u : K} : (new d i n u D).time ≤ 4+d.len*5+30 := by
  have h := tab_le (p:=fun _ => Pulse.ref (0:K)) d (n:=1) (by simp)
  simp only [new,row,bind_time,ref_time,Pulse.join,Pulse.put,Pulse.cons]
  omega


end
end FastLDMI.Resin
