import FastLDMI.TS2.Sparse.Paint

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Sparse

open Compress Projection Refill
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r x : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)} {d : Axis V}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {ρ : Fin l → V} {α : V ≃ Fin n} {δ : MM.Bank}

variable {mix : Fin n → Fin l → K} {Z : Patch V K m}
    {W : Matrix V (Fin m) K}

def commit (J : Finset V) (U : V → Fin m → K)
    (T : V → Finset (Fin m)) (z : V → ℕ) := do
  let g ← ref J
  let u ← ref (Matrix.of U)
  let v ← ref T
  let w ← ref z
  ref (Patch.mk g u v w)

def enter (d : Axis V) (a : Axis (Fin m)) (s : Slots V) (x : V)
    (e : Fin m → V) (π : V → Fin m) (Y : Record (Fin m) K)
    (D : Finset (Fin m)) (W : Matrix V (Fin m) K) := do
  let J ← inside d e π
  let U ← tab d (choose J π (fun i => Y.vector i) (fun i => read (fun j => W j) i))
  let T ← tab d (choose J π Y.pick (fun _ => ref D))
  let z ← assign d a x s e J T
  commit J U T z

theorem enter_ok (d : Axis V) (a : Axis (Fin m)) (u : s.Total B f)
    (y : Function.LeftInverse π e)
    (v : Patch.Valid s h x w B f e (graft J π Y D W 0)) :
    let z := enter d a s x e π Y D W
    Patch.Ready s h x w B f e z.val ∧ z.time ≤ 88+d.len*(212+m*23) := by
  have g := tab_le d (choose_time J π (fun i => Y.vector i) (fun i => read (fun j => W j) i)
    (fun _ => le_rfl))
  have q := tab_le d (choose_time J π Y.pick (fun _ => ref D) (fun _ => Nat.le_of_ble_eq_true rfl))
  have j : univ.image e = J := v.core
  obtain ⟨r,t⟩ := assign_ok d a u v
  have z := ready u v r
  have y₁ (A : Type) (Y : Fin m → A) (W : V → Pulse A) :
      (tab d (choose J π Y W)).val = fun i => if i ∈ J then Y (π i) else (W i).val :=
    funext (choose_val J π Y W)
  simp only [enter,bind_val,bind_time,inside_val d y,j,y₁,ref_val]
  refine ⟨z,?_⟩
  have b := inside_time d e π
  change (assign d a x s e J (fun i => if i ∈ J then Y.pick (π i) else D)).time ≤ _ at t
  simp only [commit,bind_time,ref_time]
  linarith

end Sparse

end
end FastLDMI.TS2
