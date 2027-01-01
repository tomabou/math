import FastLDMI.Global.Pack

/-! # Dependent length tags for the allocated shadow -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}


abbrev Dock (T I K : Type) (n : ℕ) :=
  Payload (Axes T I) (Axes T I ⊕ Fin n) K

def stored (x : Dock T I K n) : Cargo T I K := some ⟨n,x⟩

def save (x : Dock T I K n) : Pulse (Cargo T I K) := do
  let _ ← Pulse.ref n
  let _ ← Pulse.ref x
  let z ← Pulse.ref (Sigma.mk (β:=Dock T I K) n x)
  Pulse.ref (some z)

theorem save_ok (x : Dock T I K n) : (save x).Ensures (· = stored x) 7 := ⟨rfl,le_rfl⟩

def same (m n : ℕ) := do
  let a ← Pulse.le m n
  let b ← Pulse.le n m
  Pulse.both a b

theorem same_val (m n : ℕ) : (same m n).val ↔ m = n := by
  simp only [same,Pulse.bind_val,Pulse.both_val,Pulse.le,decide_eq_true_eq];omega

def take (n : ℕ) (z : Cargo T I K) : Pulse (Option (Dock T I K n)) :=
  Pulse.cases z (fun _ => Pulse.ref none) fun x =>
    Pulse.branch (same x.1 n) (same_val _ _)
      (fun e => do
        let a ← Pulse.ref x.2
        Pulse.ref (some (e ▸ a)))
      (fun _ => Pulse.ref none)

theorem take_ok (x : Dock T I K n) :
    (take n (stored x)).Ensures (· = some x) 20 := by
  simp only [Pulse.Ensures,take,Pulse.cases,stored]
  rw [(Pulse.branch_yes (rfl : n=n)).1,(Pulse.branch_yes (rfl : n=n)).2]
  simp only [same,Pulse.bind_time,Pulse.both,Pulse.le,Pulse.test_time,Pulse.ref_time,ite_self,
    Pulse.bind_val,Pulse.ref_val]
  exact ⟨trivial,le_rfl⟩

end
end FastLDMI.Global.Cache
