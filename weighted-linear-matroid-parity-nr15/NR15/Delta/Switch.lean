import NR15.Shore.Twist
import NR15.Tier.MePaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Transmit

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR15.Log NR15.Ruler NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m l b r d : ℕ} [NeZero n]
  {i j : Fin n} {x y : Fin n → F} {f g : Mem F}
  {A B G K D V₁ V₂ : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {z : Ledger F} {op : Sparse.Diagonal F} {X Y : Grid F}

variable {P : Type} {a : ι → P} {u v : ι → Grid F}
  {p q : ι → Log.Book F} {y : ι → Ledger F} {o : ι → Sparse.Diagonal F}
  {r₀ d₀ b₀ c₀ k₀ : ι → ℕ} {j₀ : ι → Grid F × Grid F}


open NR15.Root.High.Logbook
variable {cap : Fin n → ℕ}


def cross (d n : ℕ) (op : Sparse.Diagonal F) (U : Grid F × Grid F) :=
  let g := sway n d op U.2
  let y := sway d n op (mirror d n g)
  (y,mirror n d y)

theorem switched {U : Grid F × Grid F} (h : Twist G d op cap) (e : Twin d n K U) :
    Twin d n (transport G K) (cross d n op U) := by
  have q : Table n d (G*K)ᵀ (sway n d op U.2) := by
    intro j i a b
    have w : View d (U.2 j.val) (fun u => K u j) := fun u v => e.snd j u a v
    exact line_trim h.grid h.entries a w _ b
  have v := turn_table q
  rw [Matrix.transpose_transpose] at v
  have r : Block n G := separated (fun i j _ => iff_of_true i.isLt j.isLt)
  have w : Table d n (transport G K) (cross d n op U).1 := by
    intro j i a b
    have s : View n (mirror d n (sway n d op U.2) j.val) ((G*K) j) := fun u h => v j u a h
    have p := line_trim r h.entries a s i b
    dsimp only [cross]
    rw [p,transport,Matrix.mul_apply,Matrix.mulVec,dotProduct]
    exact sum_congr rfl fun _ _ => mul_comm ..
  exact ⟨w,turn_table w⟩

theorem pay_cross (t : Budget T) (pn : Paid F a r₀ T) (pd : Paid F a d₀ T)
    (po : Paid F a o T) (px : Paid F a j₀ T) (c : ∀ i, Area (r₀ i) (d₀ i) (T i)) :
    Paid F a (fun i => cross (d₀ i) (r₀ i) (o i) (j₀ i)) T := by
  have q := pay_sway t pn pd po px.snd c
  have v := pay_mirror t pd pn q (fun i => (c i).swap)
  have w := pay_sway t pd pn po v (fun i => (c i).swap)
  exact w.pair (pay_mirror t pn pd w c)


end NR15.Transmit
