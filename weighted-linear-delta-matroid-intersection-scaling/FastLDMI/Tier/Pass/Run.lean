import FastLDMI.Tier.Pass.Schedule

/-! # Charging only actual edits plus the linear scheduler -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Pass
open Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


def run {X : Type} (x : Bool) (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) (p : Fin k → Traverse.Entry V K → X → Pulse X) :=
  descend (visit x t r e D F p) k le_rfl

def fee (l : ℕ) (P : Fin k → Prop) [DecidablePred P] (g : Fin k → ℕ) :=
  3+k*visitFee l+∑ i, if P i then g i else 0

omit [Fintype V] [Field K] in
theorem run_spec {X Y : Type} (x : Bool) {P : Fin k → Prop} [DecidablePred P]
    (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) (p : Fin k → Traverse.Entry V K → X → Pulse X)
    (R : ℕ → X → Y → Prop) (f : Fin k → Y → Y) (g : Fin k → ℕ)
    (u : ∀ i, serves x t e D F i ↔ P i)
    (skip : ∀ (i : Fin k) A B, ¬P i → R (i.val+1) A B → R i.val A B)
    (z : ∀ (i : Fin k) A B, P i → R (i.val+1) A B →
      R i.val (p i (F i) A).val (f i B) ∧ (p i (F i) A).time ≤ g i)
    (A : X) (B : Y) (a : R k A B) :
    R 0 (run x t r e D F p A).val (down (keep P f) k le_rfl B) ∧
      (run x t r e D F p A).time ≤ fee r.len P g := by
  let c (i : Fin k) := visitFee r.len + if P i then g i else 0
  suffices v : ∀ (i : Fin k) A B, R (i.val+1) A B →
      R i.val (visit x t r e D F p i A).val (keep P f i B) ∧
      (visit x t r e D F p i A).time + 11 ≤ c i by
    simpa only [run,c,fee,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,add_assoc] using charged R (keep P f) c v A B a
  intro i X Y d
  have b := visit_time x t r e D F p i X
  simp only [visit_val,u i]
  simp only [u i] at b
  unfold c
  by_cases h : P i
  · rw [if_pos h,keep_true h,if_pos h]
    rw [if_pos h] at b
    exact ⟨(z i _ _ h d).1,b.trans (Nat.add_le_add_left (z i _ _ h d).2 _)⟩
  rw [if_neg h,keep_false h,if_neg h]
  rw [if_neg h] at b
  exact ⟨skip i _ _ h d,b⟩

end
end FastLDMI.Tier.Pass
