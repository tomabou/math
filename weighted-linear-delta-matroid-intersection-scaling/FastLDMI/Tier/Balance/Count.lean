import FastLDMI.Tier.Balance.Depth

/-! # Owner counts by a scalar histogram for any selected set -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Balance
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}


variable {r₀ r₁ : Moment V} {c₀ c₁ : Cut V} {T : Agenda V} {H : Sequence ξ s T} 
variable {d₀ d₁ : Groups V}

variable {p₀ : V → Option (Cut V)} {u d₂ : V → V}


open Pulse

def inc (k : V → V) (S : Finset V) (i : V) (z : V → ℕ) := do
  let t ← bit S i
  test t (fun _ => do
    let h ← Pulse.read k i
    let x ← Pulse.read z h
    let r ← plus x 1
    Pulse.put z h r) (fun _ => ref z)

theorem inc_val (k : V → V) (S : Finset V) (i : V) (z : V → ℕ) (h : V) :
    (inc k S i z).val h = (if i ∈ S ∧ k i = h then 1 else 0) + z h := by
  simp only [inc,bind_val,bit,Pulse.read,test_val,ref_val,Pulse.put,plus,decide_eq_true_eq]
  by_cases e : k i = h
  · subst h;by_cases y : i ∈ S <;> simp [y,add_comm]
  by_cases y : i ∈ S <;> simp [Function.update_of_ne (Ne.symm e),e,y]

theorem inc_time (k : V → V) (S : Finset V) (i : V) (z : V → ℕ) :
    (inc k S i z).time ≤ 22 := by
  simp only [inc,bind_time,bit,Pulse.read,test_time,ref_time,Pulse.put,plus]
  split <;> decide

def histogram (v : Axis V) (k : V → V) (S : Finset V) := do
  let z ← tab v fun _ => ref 0
  roll v.indices ref z (inc k S)

theorem hist_sum (l : List V) (k : V → V) (S : Finset V) (h : V) :
    (roll l ref (fun _ => 0) (inc k S)).val h =
      (l.map fun i => if i ∈ S ∧ k i = h then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    exact inc_val .. 

theorem histogram_val (v : Axis V) (k : V → V) (S : Finset V) (h : V) :
    (histogram v k S).val h = (S.filter fun i => k i = h).card := by
  have e := hist_sum v.indices k S h
  have d : v.indices.toFinset = univ := by ext; simp [v.contains]
  rw [← List.sum_toFinset _ v.nodup,d,←sum_filter] at e
  have a : univ.filter (fun i => i ∈ S ∧ k i = h) = S.filter fun i => k i = h := by
    ext; simp
  rw [a] at e
  simpa using e

theorem histogram_time (v : Axis V) (k : V → V) (S : Finset V) :
    (histogram v k S).time ≤ 8+v.len*34 := by
  have a := tab_le v (n:=1) (p:=fun _ => ref (0:ℕ)) (fun _ => le_rfl)
  have b := roll_le (p:=ref) v.indices (tab v (fun _ => ref 0)).val (inc k S) (n:=1)
    (fun _ => le_rfl) (inc_time k S)
  change _ ≤ 3+v.len*(1+22+6) at b
  simp only [histogram,bind_time];omega
end
end FastLDMI.Tier.Balance
