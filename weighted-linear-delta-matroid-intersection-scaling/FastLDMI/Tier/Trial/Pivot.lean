import FastLDMI.Tier.Trial.Projection

/-!
# One metered principal pivot with the physical projection

These routines consume the same grid as the odd solver. Only Boolean
success and the physical square are retained.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

variable {L₀ : Finset V} {A : Polar.Change (Fin m) K}
  {E₀ : Finset (Fin (k+k))} {G₀ G₁ : Square K m k}
  {i₀ j₀ : Fin k}

variable {D₀ J₀ : Finset (Fin m)} {b h : Fin m}
  {Y₀ : Rect K k (GridSize m k)} {W₀ : Rect K k m}

variable {S₀ T₀ B₀ C₀ ε : ℝ} {g : Kernels} {N M₀ u₀ : ℕ}

open Tier.Emit (ordinal ordinal_len)

def upperLeft (X : Sq K (m+n)) := fill (ordinal m) (ordinal m) fun i j => do
  let u ← ref (Fin.castAdd n i)
  let v ← ref (Fin.castAdd n j)
  Pulse.cell X u v

omit [Field K] in
theorem upperLeft_val (X : Sq K (m+n)) :
    (upperLeft X).val = Frontier.core (Pending.decode X) := rfl

omit [Field K] in
theorem upperLeft_time (X : Sq K (m+n)) :
    (upperLeft X).time ≤ 6+m*(8+m*15) := by
  refine (fill_time (ordinal m) (ordinal m) (n:=11) ?_).trans ?_
  · exact fun _ _ => le_rfl
  rw [ordinal_len]

def pivotCost (B C ε : ℝ) (N m k r M u : ℕ) (mode : Adapt.Mode) :=
  224*(m+1)^2 + Forward.pivotCost B C ε N (GridSize m k) r M u mode

variable [DecidableEq K]

def pivot (g : Kernels) (F : Jobs V K k) (X : Square K m k) (D : Finset (Fin m)) := do
  let b ← principal F D
  let h ← ref g.wide
  let d ← ref g.menu
  let y ← invoke (compressed h d b X)
  let t ← fst y
  let z ← snd y
  let H ← upperLeft z
  Pulse.join t H

structure Proved (A : Polar.Change (Fin m) K) (D : Finset (Fin m)) (v : Bool × Sq K m) : Prop where
  test : v.1 = true ↔ Shows (A * graph D 0) ∅
  showAt : v.1 = true → Projection A D v.2

section
omit [Fintype V] [DecidableEq V]

omit [Field K] [DecidableEq K] in
theorem principal_card (F : Jobs V K k) (D : Finset (Fin m)) :
    (Schur.mask (top F D)).card = D.card + (mandatory F k).card :=
  marks_card .. 

theorem arranged (h : 0 < m) (w : GridSize m k+2 ≤ N) (z : Realizes g ε S₀ T₀ B₀ C₀)
    (a : N ≤ M₀^2) (b : N ≤ u₀^4) :
    Redo.Scale g ε S₀ T₀ B₀ C₀ (GridSize m k) (GridSize m k) N 0 M₀ u₀ 1 :=
  ⟨z,by unfold GridSize; omega,w,le_rfl,a,b,by decide,.inl (by decide)⟩

theorem pivot_spec (z : Realizes g ε S₀ T₀ B₀ C₀)
    (p : Pull (Pending.decode G₀) (mandatory F k) A)
    (h : k ≤ m) (l : 0 < m) (w : GridSize m k+2 ≤ N) (a : N ≤ M₀^2)
    (b : N ≤ u₀^4) (D : Finset (Fin m)) (mode : Adapt.Mode) :
    let y := pivot g F G₀ D
    Proved A D y.val ∧ y.time ≤ pivotCost B₀ C₀ ε N m k (D.card+(mandatory F k).card) M₀ u₀ mode := by
  have v := compressed_valid z.schur.good z.menu.good (top F D) G₀
  obtain ⟨u,x⟩ := packed_result (D₀:=D) p v
  have q := compressed_le z.schur.good z.menu.good (top F D) G₀
  have c : (Schur.mask (top F D)).card ≤ GridSize m k :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [principal_card] at q c
  have j := q.trans (Forward.pivot_bound (arranged l w z a b) c K mode)
  have r := principal_time F D
  have t := upperLeft_time (m:=m) (n:=k+k) (compressed g.wide g.menu (top F D) G₀).value.2
  simp only [pivot,bind_val,bind_time,ref_val,ref_time,invoke_val,invoke_time,principal_val,
    Pulse.fst,Pulse.snd,upperLeft_val,Pulse.join,pivotCost]
  refine ⟨⟨u,x⟩,?_⟩
  unfold GridSize at r
  linarith only [j,r,t,h,show 0 ≤ m^2 by omega,show 0 ≤ m by omega]

end

end
end FastLDMI.Tier.Trial
