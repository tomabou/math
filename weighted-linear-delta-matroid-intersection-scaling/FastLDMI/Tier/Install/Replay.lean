import FastLDMI.Tier.Install.Update

/-! # Upward loop including loop dispatch and the final control test -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {z : Bin V K} {b : Bed V K} {c : V → Twig V K}


def play (r : Axis V) (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m) (A : Matrix V V K) (u : Store V K) :
    ∀ t : ℕ, t ≤ k → Pulse (Store V K)
  | 0,_ => do
    let _ ← lt 0 0
    ref u
  | t+1,d => do
    let _ ← lt 0 (t+1)
    (minus (t+1) 1).verified (P:=fun a => a+1 ≤ k) d fun a f => do
      let b ← play r e F v A u t (Nat.le_of_succ_le d)
      replace r e F v A ⟨a,f⟩ b

omit [Fintype V]

theorem play_val (r : Axis V) (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m) (u : Store V K) (t : ℕ) (d : t ≤ k) :
    (play r e F v (v.log.contacts.submatrix e e) u t d).val = replay e F v u t d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [play,bind_val,verified_val,bind_val,replace_val,ih]
    rfl

theorem play_time (r : Axis V) (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m) (A : Matrix V V K) (u : Store V K)
    (t : ℕ) (d : t ≤ k) :
    (play r e F v A u t d).time ≤ 5+t*(144*(r.len+1)) := by
  induction t with
  | zero => simp [play,lt]
  | succ t ih =>
    rw [play,bind_time,verified_time,bind_time]
    apply (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add (Nat.add_le_add_right (ih _) _) (replace_time ..)) _) _).trans
    simp only [lt,minus,Nat.succ_mul]; omega


end
end FastLDMI.Tier.Install
