import FastLDMI.Tier.Visible.Shift

/-! # Join the sparse odd tests and the translated principal pivot -/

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

structure Inputs (K : Type) (m k : ℕ) where
  rows : Rect K k m
  grid : Square K m k
  leaf : Sq K m

structure Correct (z : Route.Locus t F) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (R : Matrix V V K) (X : Square K m k) (v : Inputs K m k) : Prop where
  answers : Trial.Answers e F X D v.rows
  alt : Alt v.grid
  projection : Trial.Projection (Route.rootmap z e R) D (ideal t r e D F v.grid + v.leaf)
  leaves : v.leaf = -z.stored e

def price (B C ε : ℝ) (N M u H : ℕ) (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) :=
  let d := D.card+(mandatory F k).card
  84*(r.len+1)^2 + 1 + (64*(GridSize m k+1)^2 + 1 + (scanFee t r e D F H + 1 +
    (40*(GridSize m k+1)^2 + 1 + (Trial.cost B C ε N m k d u M .short + 1 +
      (turnFee B C ε N m k d M u .short + 1 + ((6+m*(8+m*15))+1+1))))))

variable {S₀ T₀ B₀ C₀ ε : ℝ} {g : Kernels} {N M₀ u₀ : ℕ}
  {U : Polar.Change (Fin m) K}

variable [DecidableEq K]

def prepare (g : Kernels) (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) (x : Traverse.State V K) (G : Square K m k) := do
  let B ← Route.load r x
  let L ← Stream.seed (k+k) e B
  let p ← scan t r e D F G
  let A ← Route.gridAdd p L
  let w ← Trial.solve g e F A D
  let j ← turn g F D G L
  let q ← Trial.upperLeft L
  ref (Inputs.mk w j q)

theorem prepare_spec {a₀ H₀ : ℕ}
    (y : Reform.Conditions g ε S₀ T₀ B₀ C₀ m N H₀ M₀ u₀ a₀)
    (d : Regular t F) (h : k ≤ m) (b : covered F H)
    (u : Route.Candidate z r e R X D) (n : z.contact = Route.roots (z.stage 0)) :
    (prepare g t r e D F (z.stage 0) (middle t r e D F R)).Ensures
      (Correct z r e D R X) (price B₀ C₀ ε N M₀ u₀ H t r e D F) := by
  have w : GridSize m k+2 ≤ N := by
    have o := y.size
    unfold GridSize at *
    omega
  obtain ⟨v,a⟩ := scan_spec d b r e D u.alt
  have p := v.plus (z.stored_alt e)
  rw [← u.matrix] at p
  obtain ⟨f,q⟩ := solve_spec y.bank p d.nested u.tests h w y.thin y.wide .short
  dsimp only [prepare,price]
  apply after_time (Route.load_time ..)
  rw [Route.load_val,← n]
  apply after_time (Stream.seed_time ..)
  rw [seed_film]
  apply after_time a
  apply after_time (Route.gridAdd_time ..)
  rw [Route.gridAdd_val,add_film]
  apply after_time q
  apply (turn_spec y.bank d u h y.pos w y.thin y.wide .short).then_do
  rintro j ⟨l,c⟩
  apply after_time (Trial.upperLeft_time ..)
  rw [core_film]
  exact ⟨⟨f,l,c,rfl⟩,le_rfl⟩

end
end FastLDMI.Tier.Visible
