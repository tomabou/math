import FastLDMI.Tier.Focus.Height

/-! # The exact grid after opening all large branches -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Focus
open Polar Arbor Unroll Inventory Pulse Traverse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}
  {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Traverse.Entry V K}
  {u : Store V K} {es : List (Traverse.Entry V K)}

open Stream Material MM MM.Schur Polar.Frontier TimeSplit Sweep
variable {m n k H : ℕ} {e : V ≃ Fin m} {w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}
  {F : Jobs V K k} {i₀ j₀ : Fin k}
  {ε C : ℝ} {d : Bank} {u₀ M₀ : ℕ} {R : Matrix V V K}


def dense (t : Policy) (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k)
    (d : Bank) (H : ℕ) (B : Matrix V V K) := do
  let G ← widthGrid k e B
  let xs ← emitUpper t r e F
  invoke (materialize d H G xs)

def loadFee (C ε : ℝ) (m k u M a b : ℕ) :=
  1100*(m+1)^2 + issuePrice m a b + materialPrice C ε m k u M a b

def primary (t : Policy) (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k)
    (B : Matrix V V K) :=
  applyList (Stream.seed (k+k) e B).val (upper t r e F k le_rfl)

theorem dense_spec (r : Axis V) (e : V ≃ Fin m) (w : Walk t y p q es x a b)
    (u : ∀ s ∈ es, Packed e s) (v : t.limit = some H)
    (z : Regime d ε C H (Material.scale (GridSize m es.length)) u₀ M₀) (r₀ : u₀ ≤ M₀)
    (g : Alt R) :
    let d₁ := dense t r e es.get d H R
    d₁.val = primary t r e es.get R ∧
      d₁.time ≤ loadFee C ε m es.length u₀ M₀ (a-p) (b-q) := by
  obtain ⟨j,l,q₁,c⟩ := measure r w e u v
  have y := Material.process z (seed_alt _ e g) j r₀ (L:=1)
    (l.trans (by unfold GridSize; omega))
  have k : es.length ≤ m := by
    have t := w.length.trans (Unroll.count_le _)
    rw [← r.length_eq,axis_length r e] at t; omega
  have p₀ := widthGrid_time es.length e R k
  have q₀ := emit_time t r e w
  have o := y.2.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ q₁) _))
    (Nat.mul_le_mul_left _ c)) _)
  simp only [dense,bind_val,bind_time,widthGrid_val,invoke_val,invoke_time,primary]
  refine ⟨by rw [y.1,emit_val],?_⟩
  change _ ≤ materialPrice C ε m es.length u₀ M₀ (a-p) (b-q) at o
  have : 0 < (m+1)^2 := by positivity
  unfold loadFee
  omega


end
end FastLDMI.Tier.Focus
