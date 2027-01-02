import NR15.Tier.MbLine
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


def mirror (d n : ℕ) (X : Grid F) : Grid F := rectangle d n fun i j => X j i

theorem turn_table (e : Table b d A X) : Table d b Aᵀ (mirror d b X) := by
  intro i j a h
  rw [mirror,rectangle_in _ a h,e _ _ h a,Matrix.transpose_apply]

def revise (d n : ℕ) (op : Sparse.Diagonal F) (z : Ledger F) (U : Grid F × Grid F) :=
  let g := pass n d op z.1.2 z.2.2 U.2
  let y := pass d n op z.1.1 z.2.1 (mirror d n g)
  (y,mirror n d y)

theorem Middle.left (h : Middle d op z V₁ V₂ G) (e : Table n d Kᵀ X) :
    Table n d (center V₁ V₂ G * K)ᵀ (pass n d op z.1.2 z.2.2 X) := by
  intro j i a b
  have w : View d (X j.val) (fun u => K u j) := fun u v => e j u a v
  exact h.short (X:=X) a w _ b

theorem Middle.right (h : Middle d op z V₁ V₂ G) (e : Table d n K X) :
    Table d n (K * (center V₁ V₂ G)ᵀ) (pass d n op z.1.1 z.2.1 X) := by
  intro j i a b
  have w : View n (X j.val) (K j) := fun u v => e j u a v
  have p := h.long (X:=X) a w i b
  rw [p,Matrix.mul_apply,Matrix.mulVec,dotProduct]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem Middle.apply {U : Grid F × Grid F} (h : Middle d op z V₁ V₂ G) (e : Twin d n K U) :
    Twin d n (transport (center V₁ V₂ G) K) (revise d n op z U) := by
  have v := turn_table (h.left e.snd)
  rw [Matrix.transpose_transpose] at v
  exact ⟨h.right v,turn_table (h.right v)⟩

end NR15.Transmit
