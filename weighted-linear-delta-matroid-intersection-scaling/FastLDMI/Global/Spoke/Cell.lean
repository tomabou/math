import FastLDMI.Global.Spoke.Harvest

/-! # Runtime data of one solved child -/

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

    {D₀ : Finset U} {b₀ : V → Finset V} {r₀ : V → Writer V} {n₀ : U → ℕ}

structure Cell (V K : Type) where
  price : V → ℤ
  height : V → ℕ
  matrix : Engine V K
  support : Writer V

def mkCell (q : V → ℤ) (h : V → ℕ) (f : Engine V K) (u : Writer V) := do
  let a ← ref q
  let b ← ref h
  let c ← ref f
  let d ← ref u
  ref (Cell.mk a b c d)

structure Fits (γ H : ℕ) (C : Finset V) (h : V) (X : Info V K) (b : Cell V K) : Prop where
  price : ∀ i ∈ C, b.price i = X.price i
  height : ∀ i ∈ C, b.height i = X.height i
  matrix : Writes (Isle.inside C) X.transform (fee γ H * C.card) b.matrix
  support : Marks C h X.output (amount γ C) b.support

def Range (γ H : ℕ) (C : Finset V) (m : V → V) (X : Info V K) (z : V → Cell V K) :=
  ∀ i ∈ sons C m, Fits γ H (part C m i) i X (z i)

variable {z₀ : Cell V K}

theorem Fits.mono (p : Fits γ H C h X z₀) (g : H ≤ R) : Fits γ R C h X z₀ :=
  ⟨p.price,p.height,fun y => (p.matrix y).mono
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ g))),p.support⟩

def newborn (K : Type) (v : Axis V) (q : V → ℤ) (h : V) := do
  let y ← tab v fun i => do
    let m ← equal v i h
    test m (fun _ => ref 0) (fun _ => ref 1)
  mkCell q y (instant V K) (writeLeaf h)

theorem newborn_ok (v : Axis V) (p : Sprout (Isle.inside C) h q L X)
    (a : h ∈ C) (z : ∀ i j, i ∈ C → j ∈ C → i ≠ h → j ≠ h → i = j) (γ H : ℕ) :
    (newborn K v q h).Ensures (Fits γ H C h X) (14+v.len*11) := by
  constructor
  · refine ⟨fun i e => (p.rate i e).symm,?_,instant_ok p a _ _,leaf_mark p a z _⟩
    intro i e
    simp [newborn,mkCell,tab_val,equal,test_val,p.age _ e]
  unfold newborn
  rw [bind_time]
  have t := tab_le v (p:=fun i => do
      let m ← equal v i h
      test m (fun _ => ref 0) (fun _ => ref 1)) (n:=7) (by
        intro i; simp only [bind_time,equal,test_time,ref_time];split <;> decide)
  simp only [mkCell,bind_time,ref_time]; omega

end
end FastLDMI.Global.Spoke
