import FastLDMI.Tier.Balance.Represent

/-! # Constructing all runtime views of the child level -/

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

def keyCode (k u d₂ : V → V) (f : V → Bool) (i : V) := do
  let h ← Pulse.read k i
  let b ← Pulse.read f i
  test b (fun _ => Pulse.read d₂ h) (fun _ => Pulse.read u h)

def tickCode (p₀ : V → Option (Cut V)) (k : V → V) (r : V → Moment V)
    (f : V → Bool) (i : V) := do
  let b ← Pulse.read f i
  test b (fun _ => do
    let h ← Pulse.read k i
    let e ← Pulse.read p₀ h
    Pulse.cases e (fun _ => Pulse.read r i) (fun t => ref t.tick)) (fun _ => Pulse.read r i)

theorem keyCode_time (k u d₂ : V → V) (f : V → Bool) (i : V) :
    (keyCode k u d₂ f i).time ≤ 13 := by
  simp only [keyCode,bind_time,Pulse.read,test_time,ite_self];decide

theorem tickCode_time (p₀ : V → Option (Cut V)) (k : V → V) (r : V → Moment V)
    (f : V → Bool) (i : V) : (tickCode p₀ k r f i).time ≤ 20 := by
  simp only [tickCode,bind_time,Pulse.read,test_time,Pulse.cases]
  cases p₀ (k i) <;> simp only [ref_time] <;> split <;> decide

def otherCode (k u : V → V) (i : V) := do
  let h ← Pulse.read k i
  Pulse.read u h

theorem otherCode_time (k u : V → V) (i : V) : (otherCode k u i).time ≤ 7 := le_rfl

def classify (v : Axis V) (p : V → Option (Cut V)) (u d₂ : V → V) (d : Groups V)
    (f : V → Bool) := do
  let k ← ref d.key
  let t ← ref d.tick
  let a ← tab v (keyCode k u d₂ f)
  let b ← tab v (tickCode p k t f)
  let c ← tab v (otherCode k u)
  let w ← ref (Groups.mk a b)
  let s ← ref (RestorePrice.Move.mk f c)
  Pulse.join w s

theorem classify_val (v : Axis V) (p : V → Option (Cut V)) (u d₂ : V → V) (d : Groups V) :
    (classify v p u d₂ d (side p d.key)).val = (child p u d₂ d,move p u d.key) := by
  have x : (tab v (keyCode d.key u d₂ (side p d.key))).val = (child p u d₂ d).key := by
    funext i
    simp only [tab_val,keyCode,bind_val,Pulse.read,test_val,child]
  have y : (tab v (tickCode p d.key d.tick (side p d.key))).val = (child p u d₂ d).tick := by
    funext i
    simp only [tab_val,tickCode,bind_val,Pulse.read,test_val,Pulse.cases,child]
    cases p (d.key i) <;> rfl
  simp only [classify,bind_val,ref_val,x,y]; rfl

theorem classify_time (v : Axis V) (p : V → Option (Cut V)) (u d₂ : V → V) (d : Groups V)
    (f : V → Bool) : (classify v p u d₂ d f).time ≤ 27+v.len*52 := by
  have x := tab_le v (keyCode_time d.key u d₂ f)
  have y := tab_le v (tickCode_time p d.key d.tick f)
  have z := tab_le v (otherCode_time d.key u)
  simp only [classify,bind_time,ref_time,ref_val,Pulse.join];omega
end
end FastLDMI.Tier.Balance
