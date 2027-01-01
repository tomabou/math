import FastLDMI.Tier.Visible.Translate

/-! # Metered translations before and after the pivot -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Visible
open Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}

variable {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}

def subtract (X Y : Sq K n) := Pulse.fill (ordinal n) (ordinal n) fun i j => do
  let a ← Pulse.cell X i j
  let b ← Pulse.cell Y i j
  fsub a b

theorem subtract_val (X Y : Sq K n) : (subtract X Y).val = X-Y := rfl

theorem subtract_time (X Y : Sq K n) :
    (subtract X Y).time ≤ 40*(n+1)^2 := by
  unfold subtract
  refine (fill_time _ _ (n:=20) (fun _ _ => by simp [fsub])).trans ?_
  rw [ordinal_len]
  nlinarith

variable {S₀ T₀ B₀ C₀ ε : ℝ} {g : Kernels} {N M₀ u₀ : ℕ}
  {U : Polar.Change (Fin m) K}

variable [DecidableEq K]

def turn (g : Kernels) (F : Jobs V K k) (D : Finset (Fin m)) (G L : Square K m k) := do
  let A ← Route.gridAdd G L
  let v ← pivot g F A D
  let B ← snd v
  subtract B L

theorem pivot_paid (z : Realizes g ε S₀ T₀ B₀ C₀)
    (h : k ≤ m) (l : 0 < m) (w : GridSize m k+2 ≤ N) (a : N ≤ M₀^2)
    (b : N ≤ u₀^4) (mode : Adapt.Mode) (F : Jobs V K k) (G : Square K m k)
    (D : Finset (Fin m)) :
    (pivot g F G D).Ensures (PivotResult G (Trial.top F D))
      (Trial.pivotCost B₀ C₀ ε N m k (D.card+(mandatory F k).card) M₀ u₀ mode) := by
  have v := compressed_valid z.schur.good z.menu.good (Trial.top F D) G
  have q := compressed_le z.schur.good z.menu.good (Trial.top F D) G
  have c : (Schur.mask (Trial.top F D)).card ≤ GridSize m k :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [Trial.principal_card] at q c
  have j := q.trans (Forward.pivot_bound (Trial.arranged l w z a b) c K mode)
  have x := Trial.principal_time F D
  simp only [Ensures,pivot,bind_val,bind_time,ref_val,ref_time,invoke_val,invoke_time,
    Trial.principal_val,Trial.pivotCost]
  refine ⟨v,?_⟩
  unfold GridSize at x
  linarith only [j,x,h,show 0 ≤ m^2 by omega,show 0 ≤ m by omega]

def turnFee (B C ε : ℝ) (N m k r M u : ℕ) (mode : Adapt.Mode) :=
  40*(GridSize m k+1)^2 + 1 +
    (Trial.pivotCost B C ε N m k r M u mode + 1 + (3 + 40*(GridSize m k+1)^2))

theorem turn_spec (y : Realizes g ε S₀ T₀ B₀ C₀) (d : Regular t F)
    (a₀ : Route.Candidate z r e R X D)
    (h : k ≤ m) (l : 0 < m) (w : GridSize m k+2 ≤ N) (a : N ≤ M₀^2)
    (b : N ≤ u₀^4) (mode : Adapt.Mode) :
    (turn g F D (middle t r e D F R) (film (k+k) (z.stored e))).Ensures
      (fun v => Alt v ∧ Trial.Projection (Route.rootmap z e R) D
        (ideal t r e D F v + -z.stored e))
      (turnFee B₀ C₀ ε N m k (D.card+(mandatory F k).card) M₀ u₀ mode) := by
  unfold turn turnFee
  apply after_time (Route.gridAdd_time ..)
  rw [Route.gridAdd_val,add_film]
  apply (pivot_paid y h l w a b mode ..).then_do
  intro v p
  apply after_time (show (snd v).time ≤ 2 from le_rfl)
  rw [Ensures,subtract_val,sub_film]
  exact ⟨decision d a₀ p,subtract_time ..⟩

end
end FastLDMI.Tier.Visible
