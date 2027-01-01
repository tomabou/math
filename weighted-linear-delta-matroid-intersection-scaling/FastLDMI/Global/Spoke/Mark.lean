import FastLDMI.Global.Spoke.Bundle

/-! # Gathering independently requested child supports in a shared mask -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ} {p : Engine U K}


abbrev Writer (V : Type) := V → (V → Bool) → Pulse (V → Bool)

def Union (x : V → Bool) (J : V → Prop) (y : V → Bool) :=
  ∀ i, y i ↔ (x i ∨ J i)

def Marks (C : Finset V) (h : V) (b : V → Finset V)
    (n : ℕ) (w : Writer V) :=
  ∀ i ∈ C, i ≠ h → ∀ x, (w i x).Ensures (Union x (· ∈ b i)) n

def amount (γ : ℕ) (C : Finset V) := 100*(γ+1)*C.card^2

def pencil (a b : V) (x : V → Bool) := do
  let y ← put x a true
  put y b true

def writeLeaf (h : V) : Writer V := fun i x => pencil h i x

theorem leaf_mark (t : Sprout (Isle.inside C) h q L X) (g : h ∈ C)
    (z : ∀ i j, i ∈ C → j ∈ C → i ≠ h → j ≠ h → i = j) (γ : ℕ) :
    Marks C h X.output (amount γ C) (writeLeaf h) := by
  intro i p v y
  constructor
  · intro j
    by_cases m : j = i
    · simp [writeLeaf,pencil,Pulse.put,m,t.payload i i p p,v]
    by_cases r : j = h
    · simp [writeLeaf,pencil,Pulse.put,m,r,t.payload i h p g,v,Ne.symm v]
    have e : j ∉ C := fun u => m (z j i u p r v)
    simp [writeLeaf,pencil,Pulse.put,r,m,(t.off _ p _ e).1]
  change 9 ≤ _
  have l : 0 < (γ+1)*C.card^2 := Nat.mul_pos (Nat.succ_pos _) (pow_pos (card_pos.mpr ⟨h,g⟩) _)
  rw [amount,mul_assoc]
  omega

def enlist (e : U → V) (m : V → V) (r : V → Writer V)
    (D : Finset U) (i : U) (b : V → Bool) := do
  let p ← bit D i
  test p (fun _ => do
    let y ← Pulse.read e i
    let u ← Pulse.read m y
    let g ← Pulse.read r u
    g y b) (fun _ => ref b)

def enlistAll (a : Axis U) (e : U → V) (m : V → V) (r : V → Writer V)
    (D : Finset U) (b : V → Bool) :=
  roll a.indices ref b (enlist e m r D)

end
end FastLDMI.Global.Spoke
