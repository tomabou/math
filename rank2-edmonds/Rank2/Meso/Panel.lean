import Rank2.Meso.Project

/-! Proof of the sampled panel computation and its budget for each matrix shape. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

variable {I J T U V : Type} [Fintype I] [Fintype J] [Fintype T] [Fintype U] [Fintype V]
    {W : Wire} {z : W K} {r : U → I} {l : V → J}
    {i j v₀ t₀ w' N : ℕ}

def panelH (N H h : ℕ) := h + prodH N H h h + 3

def panelW (w w' : ℕ) := w+52*w'

structure Rated (q : MM.Product U V T) (N w w' H : ℕ) : Prop where
  valid : MM.Valid q w H
  wide : Fintype.card U ≤ N
  tall : Fintype.card V ≤ N
  narrow : Fintype.card T ≤ N
  budget : Budget (Fintype.card U) (Fintype.card V) (Fintype.card T) w'

theorem rate (hp : Stripe.Box i j t w H) (hb : Budget i j t w')
    (hi : Fintype.card U ≤ i) (hj : Fintype.card V ≤ j) (ht : Fintype.card T ≤ t)
    (hu : Fintype.card U ≤ N) (hv : Fintype.card V ≤ N) (hw : Fintype.card T ≤ N) :
    ∃ q : MM.Product U V T, Rated q N w w' H := by
  obtain ⟨q,hq⟩ := hp U V T hi hj ht
  exact ⟨q,hq,hu,hv,hw,hb.pos,hi.trans hb.large,hj.trans hb.middle,ht.trans hb.narrow,
    (Nat.mul_le_mul hi hj).trans hb.outer,(Nat.mul_le_mul hi ht).trans hb.left,
    (Nat.mul_le_mul ht hj).trans hb.right⟩

theorem area (hi : i ≤ w) (hij : i*j ≤ w) (ht : t ≤ 9) : matCost i j t ≤ 13*w := by
  unfold matCost
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact (Nat.add_le_add (Nat.mul_le_mul hij (by omega : t+2 ≤ 11))
    (Nat.mul_le_mul_right _ hi)).trans (by omega)

theorem show_ok {q : MM.Product U V T} {o : View W I J T} {Y : Matrix I J K}
    (hq : Rated q N w w' H) (ho : o.States g z h Y) (r : U → I) (l : V → J) :
    Cost g (o.showAt q r l) z (Y.submatrix r l) (panelW w w') (panelH N H h) := by
  obtain ⟨A,B,C,ha,hb,hc,rfl⟩ := ho
  have hv := (View.cut_ok ha r l).matAdd
    ((View.cut_ok hb r id).matMul (View.cut_ok hc id l) hq.valid hq.wide hq.narrow hq.tall)
  have hm : (A+B*C).submatrix r l =
      A.submatrix r l + B.submatrix r id * C.submatrix id l := by
    rw [Matrix.submatrix_add]
    exact congrArg (A.submatrix r l + ·) (Matrix.submatrix_mul B C r id l Function.bijective_id)
  rw [hm]
  refine hv.weaken ?_ le_rfl
  have he := hq.budget
  have h₁ := area he.large he.outer (by decide : 4 ≤ 9)
  have h₂ := area he.large he.left (by decide : 4 ≤ 9)
  have h₃ := area he.narrow he.right (by decide : 4 ≤ 9)
  have h₄ := area he.large he.outer (by decide : 9 ≤ 9)
  unfold Cost.plusW panelW
  omega

structure Panel (o : View W I J T) (r : U → I) (l : V → J)
    (p : Code W (Mat U V)) (w : ℕ) (F : ℕ → ℕ) : Prop where
  read : ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (z : W K)
    (h : ℕ) (Y : Matrix I J K), o.States g z h Y →
    Meets (p.run (height g) z) (Y.submatrix r l) w (F h)

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
theorem Panel.weaken {o : View W I J T} {p : Code W (Mat U V)} {X Y : ℕ → ℕ}
    (hp : Panel o r l p w X) (hw : w ≤ w') (hH : ∀ h, X h ≤ Y h) :
    Panel o r l p w' Y :=
  ⟨fun K _ _ g z h B hB => (hp.read K g z h B hB).weaken hw (hH h)⟩

theorem panel (o : View W I J T) (r : U → I) (l : V → J)
    (hv : ∃ q : MM.Product U V T, Rated q N w w' H) :
    ∃ p, Panel o r l p (panelW w w') (panelH N H) := by
  obtain ⟨q,hq⟩ := hv
  exact ⟨_,⟨fun _ _ _ _ _ _ _ ho => (show_ok hq ho r l).run⟩⟩

end Delay
end Rank2.Meso
