import FastLDMI.Tier.Visible.Solve

/-! # Pivot before the unmarked edits and project afterward -/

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


def ideal (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (G : Square K m k) :=
  Frontier.core (Pending.decode (Pass.down (edited t r e D F) k le_rfl G))

structure Proved (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (U : Polar.Change (Fin m) K) (v : Bool × Square K m k) : Prop where
  test : v.1 = true ↔ Shows (U * graph D 0) ∅
  alt : v.1 = true → Alt v.2
  showAt : v.1 = true → Trial.Projection U D (ideal t r e D F v.2)

variable {S₀ T₀ B₀ C₀ ε : ℝ} {g : Kernels} {N M₀ u₀ : ℕ}
  {U : Polar.Change (Fin m) K}

variable [DecidableEq K]

def pivot (g : Kernels) (F : Jobs V K k) (G : Square K m k) (D : Finset (Fin m)) := do
  let b ← Trial.principal F D
  let h ← ref g.wide
  let d ← ref g.menu
  invoke (compressed h d b G)

omit [DecidableEq K] in
theorem sound (d : Regular t F) (r : Axis V) (e : V ≃ Fin m) (a : Alt G)
    (p : Pull (Pending.decode (Pass.down (edited t r e D F) k le_rfl G)) (mandatory F k) U)
    {v : Bool × Square K m k} (b : PivotResult G (Trial.top F D) v) :
    Proved t r e D F U v :=
  ⟨b.regular.trans (Trial.packed_reg.trans ((reflects d r e D le_rfl G).symm.trans
    (p.regular _))),b.alternating a,fun h =>
    Trial.projection p (moves d r le_rfl (Trial.packed_pivot (b.swap h)) e)
      (Pending.decode_alt (down_alt _ _ _ _ _ (b.alternating a h)))⟩

theorem pivot_spec (z : Realizes g ε S₀ T₀ B₀ C₀) (d : Regular t F)
    (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m)) {R : Matrix V V K} (p : Alt R)
    (h : k ≤ m) (l : 0 < m) (w : GridSize m k+2 ≤ N) (a : N ≤ M₀^2)
    (b : N ≤ u₀^4) (mode : Adapt.Mode) :
    let y := pivot g F (middle t r e D F R) D
    Proved t r e D F (slide (Stream.root e R) * chain e F k le_rfl) y.val ∧
      y.time ≤ Trial.pivotCost B₀ C₀ ε N m k (D.card+(mandatory F k).card) M₀ u₀ mode := by
  let X := middle t r e D F R
  have u := result_pull r e p d.good
  rw [grouped d r e D] at u
  have v := compressed_valid z.schur.good z.menu.good (Trial.top F D) X
  have q := compressed_le z.schur.good z.menu.good (Trial.top F D) X
  have c : (Schur.mask (Trial.top F D)).card ≤ GridSize m k :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [Trial.principal_card] at q c
  have j := q.trans (Forward.pivot_bound (Trial.arranged l w z a b) c K mode)
  have x := Trial.principal_time F D
  simp only [pivot,bind_val,bind_time,ref_val,ref_time,invoke_val,invoke_time,
    Trial.principal_val,Trial.pivotCost]
  refine ⟨sound d r e (middle_alt _ _ _ _ _ p) u v,?_⟩
  unfold GridSize at x
  unfold X at j
  linarith only [j,x,h,show 0 ≤ m^2 by omega,show 0 ≤ m by omega]

end
end FastLDMI.Tier.Visible
