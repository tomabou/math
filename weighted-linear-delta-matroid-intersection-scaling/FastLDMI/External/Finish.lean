import FastLDMI.External.Meaning

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

theorem restrict_col (E : Matrix W V K) (i : W) (k : j ∈ C) :
    (E * cut C (1:Matrix V V K)) i j = E i j := by
  have y : ∀ t : V, (cut C 1 : Matrix V V K) t j = (1:Matrix V V K) t j := by
    intro t
    by_cases g : t = j
    · subst t; simp [cut,k]
    simp [cut,g]
  rw [Matrix.mul_apply]
  simp_rw [y]
  exact congrFun (congrFun (Matrix.mul_one E) i) j

theorem finish (a : Fits C A L p) (l : Borderless (inside C) L)
    (k : Same C Aᵀ E) (b : ∀ i, ∀ j ∈ C, F i j = p.1ᵀ i j + effects p.2.1 i j) :
    Acts C E L F := by
  have h : Same C F (Aᵀ*L) := by
    intro i j t
    have r := a.reaches
    rw [a.inside,← Matrix.mul_assoc] at r
    have d := congrFun (congrFun r i) j
    rw [restrict_col _ _ t,add_apply,restrict_col _ _ t] at d
    exact (b _ _ t).trans d.symm
  intro U _ _ e s
  rw [h.sub s,multiply_in l s,k.sub s]

theorem serve_length (v : Axis V) (w : Axis W) (d : D ⊆ C) (g : ListOK C r)
    (q : r.length ≤ C.card) (s : List (Event V K)) (k t : ℕ) (b : Bool)
    (A : Matrix V W K) :
    (drive v w C D s k t b r A).val.2.1.length ≤ C.card := by
  rw [drive_val]
  have y := Shear.correct v w d (Shear.ordered g b (Shade.guard D s k)).1 s k t b A
  have h : (order b r).length ≤ C.card := by cases b <;> simp [order,q]
  exact y.2.trans (List.countP_le_length.trans h)

theorem side (f : Forest P (inside C) x L) (a : Shade.Run P C x L r)
    (b : Bool) (φ : Finset V → Bool) :
    Borderless (inside C) (transport b φ r) := by
  cases b
  · exact Veil.sides f a φ
  exact (Veil.sides f a φ).inv

theorem compressed (a : Fits C A L p) (s : Span (inside C) e)
    (k : Borderless (inside C) L) :
    p.2.2.submatrix e e = L.submatrix e e := by
  rw [a.inside,k.left s,cut_sub s]
  have t : (1:Matrix V V K).submatrix e e = 1 := by ext i j; simp [one_apply,s.inj.eq_iff]
  rw [t,mul_one]


end
end FastLDMI.External
