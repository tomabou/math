import FastLDMI.Resin.Weld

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

theorem weld_le :
    (weld d i e r D).time + budget d D ≤ 100+budget d (add i e r D) := by
  have h := factor_le (e:=e) (r:=r)
  have j := new_le (d:=d) (i:=i) (n:=r.key) (u:=gain e r) (D:=D)
  cases D with
  | nil =>
    simp only [weld,bind_val,bind_time,ref_val,ref_time,factor_val,inspect,
      budget,add,List.length_singleton,List.length_nil]
    omega
  | cons z D =>
    simp only [weld,bind_val,bind_time,ref_val,ref_time,factor_val,inspect,Pulse.lt,test_time,
      Resin.compare,add,row,Pulse.join,Pulse.put,Pulse.cons]
    by_cases a : z.key = r.key
    · simp only [a,ne_eq,not_true_eq_false,if_true,if_false,Pulse.xor,budget,List.length_cons]
      omega
    simp only [ne_eq,a,not_false_eq_true,if_true,if_false,Pulse.xor,budget,List.length_cons,
      Nat.mul_succ]
    omega

def group (d : Axis V) : List (Note V K) → Tip K → Pulse (List (Rod V K))
  | [],_ => do let _ ← ref false;ref []
  | e::W,r => do
    let _ ← ref true
    let y ← ref e
    let _ ← ref W
    let a ← arm y
    Pulse.cases a (fun _ => do
      let j ← jump y r
      group d W j) fun i => do
      let t ← choose y r
      let j ← jump y t
      let D ← group d W j
      weld d i y t D

theorem group_val : (group d W r).val = rods W r := by
  induction W generalizing r with
  | nil => rfl
  | cons e W ih =>
    rw [group,rods]
    simp only [bind_val,ref_val,arm_val]
    cases enable e <;> simp only [Pulse.cases,bind_val,choose_val,jump_val,weld_val,ih]

theorem group_le :
    (group d W r).time ≤ 5+200*W.length+budget d (rods W r) := by
  induction W generalizing r with
  | nil => simp [group,budget,rods]
  | cons e W ih =>
    have m := arm_le (e:=e)
    rw [group,rods]
    simp only [bind_val,ref_val,bind_time,ref_time,arm_val,List.length_cons]
    cases enable e with
    | none =>
      simp only [Pulse.cases,bind_time,jump_val]
      have := ih (r:=advance e r)
      have := jump_le (e:=e) (r:=r)
      omega
    | some i =>
      simp only [Pulse.cases,bind_time,bind_val,jump_val,choose_val,group_val]
      have := ih (r:=advance e (select e r))
      have := choose_le (e:=e) (r:=r)
      have := jump_le (e:=e) (r:=select e r)
      have := weld_le (d:=d) (i:=i) (e:=e) (r:=select e r) (D:=rods W (advance e (select e r)))
      omega


end
end FastLDMI.Resin
