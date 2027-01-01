import FastLDMI.TS2.Local.Body

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Local

open Compress Projection Recursive Sparse
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C M : ℕ} {s : Slots V} {h x : V} {w : V → ℕ}
    {B β : Matrix V V K} {f : V → K} {R : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k : Fin m} {Y : Record (Fin m) K} {d : Axis V}
    {ρ : Fin l → V} {α : V ≃ Fin n} {δ : MM.Bank}
    {mix : Fin n → Fin l → K} {P : Strip.Rig (Fin m) (Labels m)}
    {u : Select.Worker m K} {permit : (Fin m → ℕ) → Prop}

variable {mode : Bool} {o : Desk K} {E : ℕ} {z : Chip.Layout V K n}

/-- Composition rule for the indexed call and return. Keeping the two
continuations abstract avoids reducing a matrix computation while
checking the dependent return type. -/
theorem flow {U A G Z : Type} {a c z t : ℕ}
    (m r : ℕ) (u : U) (f : Pulse A) {x : A} (i : Pulse (Fin m)) {j : Fin m}
    (q : U → Fin m → A → Pulse G) (b : Fin m → G → A → Pulse Z)
    {H : G → Prop} {P : Z → Prop} (f₀ : f.val = x) (f₁ : f.time ≤ a)
    (i₀ : i.val = j) (i₁ : i.time ≤ t)
    (q₀ : (q u j x).Ensures H c)
    (b₀ : ∀ g, H g → (b j g x).Ensures P z) :
    (do
      let _ ← ref m
      let _ ← ref r
      let v ← ref u
      let y ← f
      let k ← i
      let g ← q v k y
      b k g y).Ensures P (2+(2+(2+(a+1+(t+1+(c+1+z)))))) := by
  apply Pulse.local_read
  apply Pulse.local_read
  apply Pulse.local_read
  apply Pulse.fixed f₀ f₁
  apply Pulse.fixed i₀ i₁
  exact q₀.then_do b₀

end Local

end
end FastLDMI.TS2
