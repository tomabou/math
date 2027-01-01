import FastLDMI.TS2.Sparse.Assign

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

open Pulse (invoke invoke_time invoke_val)

def blend (d : Axis V) (δ : MM.Bank) (α : V ≃ Fin n) (ρ : Fin l → V)
    (π : V → Fin m) (mix : Fin n → Fin l → K)
    (X : Matrix (Fin m) (Fin m) K) := do
  let j ← pull (Strip.fin l) ρ π
  let P ← pull (Strip.fin l) j (fun i => X i)
  let Q ← invoke (TimeSplit.run δ (Matrix.of mix) (Matrix.of P))
  let G ← pull d α Q
  ref (Matrix.of G)

theorem blend_ok (u : δ.Good) (d : Axis V) (α : V ≃ Fin n) (ρ : Fin l → V)
    (π : V → Fin m) (mix : Fin n → Fin l → K)
    (X : Matrix (Fin m) (Fin m) K) :
    (blend d δ α ρ π mix X).val = effect α ρ π mix X ∧
    (blend d δ α ρ π mix X).time ≤
      20 + 22*l + 11*d.len + TimeSplit.time δ K n l m := by
  have h := pull_time (Strip.fin l) ρ π
  have b := pull_time (Strip.fin l) (π ∘ ρ) (fun i => X i)
  have c := pull_time d α (Matrix.of mix * Matrix.of ((fun i => X i) ∘ π ∘ ρ))
  simp only [Strip.fin_len] at h b
  simp only [blend,bind_time,bind_val,invoke_time,invoke_val,ref_time,ref_val,
    pull_val,TimeSplit.run_eq u]
  refine ⟨rfl,?_⟩
  omega

end Sparse

end
end FastLDMI.TS2
