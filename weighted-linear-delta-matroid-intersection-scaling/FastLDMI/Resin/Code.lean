import FastLDMI.Resin.Join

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


open Pulse

def arm (e : Note V K) := do
  let c ← ref e.coeff
  let b ← fzero c
  test b (fun _ => ref none) (fun _ => ref e.arm)

def choose (e : Note V K) (r : Tip K) := do
  let c ← ref r.factor
  let b ← fzero c
  test b (fun _ => do
    let key ← ref e.key
    let w ← Pulse.join key (1 : K)
    ref (Tip.mk w.1 w.2)) (fun _ => ref r)

def jump (e : Note V K) (r : Tip K) := do
  let c ← ref r.factor
  let h ← ref r.key
  let j ← ref e.jump
  let u ← fmul c j
  let v ← Pulse.join h u
  ref (Tip.mk v.1 v.2)

def factor (e : Note V K) (r : Tip K) := do
  let a ← ref e.coeff
  let c ← ref r.factor
  let x ← finv c
  let k ← fmul a x
  fneg k

theorem arm_val : (arm e).val = enable e := by
  simp [arm,enable,fzero,test_val]

theorem arm_le : (arm e).time ≤ 10 := by
  simp only [arm,bind_time,ref_time,fzero,test_time,ite_self];decide

theorem choose_val : (choose e r).val = select e r := by
  simp [choose,select,fzero,test_val,Pulse.join]

theorem choose_le : (choose e r).time ≤ 20 := by
  simp only [choose,bind_time,ref_time,fzero,test_time,Pulse.join];split <;> decide

theorem jump_val : (jump e r).val = advance e r := rfl

theorem jump_le : (jump e r).time ≤ 20 := by
  simp only [jump,bind_time,ref_time,fmul,Pulse.join];decide

theorem factor_val : (factor e r).val = gain e r := by
  simp [factor,fneg,fmul,finv_val,gain,div_eq_mul_inv]

theorem factor_le : (factor e r).time ≤ 20 := by
  simp only [factor,bind_time,ref_time,fneg,fmul,ref_val]
  have := finv_le r.factor
  omega


end
end FastLDMI.Resin
