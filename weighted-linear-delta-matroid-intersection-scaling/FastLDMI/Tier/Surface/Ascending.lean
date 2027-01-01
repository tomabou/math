import FastLDMI.Tier.Surface.Full

/-! # Charge the ascending loop only when an action runs -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Surface
open Contact Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


variable {L : Type}

omit [Field K] [DecidableEq V] [Fintype V] in
theorem paid {p : Fin k → L → Pulse L} (d : n ≤ k) (R : L → Prop)
    (s : Fin k → L → L) (cost : Fin k → ℕ)
    (z : ∀ (i : Fin k) x, R x → (p i x).val = s i x ∧ R (s i x) ∧ (p i x).time+11 ≤ cost i)
    (x : L) (a : R x) :
    (steps x p n d).val = Pass.up s n d x ∧ R (Pass.up s n d x) ∧
      (steps x p n d).time ≤ 3 + ∑ i ∈ Stream.setOf k n, cost i := by
  induction n with
  | zero =>
    rw [Stream.set_zero,sum_empty]
    exact ⟨rfl,a,le_rfl⟩
  | succ n ih =>
    let i : Fin k := ⟨n,d⟩
    obtain ⟨v,h,q⟩ := ih i.isLt.le
    obtain ⟨y,b,c⟩ := z i _ h
    rw [steps,Pass.up_step _ i,Stream.sum_step _ i]
    simp only [bind_val,bind_time,ref_val,ref_time,Pulse.plus,v]
    refine ⟨y,b,?_⟩
    dsimp only [i] at c q ⊢
    omega

def ascending (x : Bool) (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) (p : Fin k → Traverse.Entry V K → L → Pulse L) (A : L) :=
  steps A (visit x t r e D F p) k le_rfl

omit [Fintype V] [Field K] in
theorem ascending_spec (x : Bool) {P : Fin k → Prop} [DecidablePred P]
    (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) (p : Fin k → Traverse.Entry V K → L → Pulse L)
    (R : L → Prop) (f : Fin k → L → L) (g : Fin k → ℕ)
    (u : ∀ i, serves x t e D F i ↔ P i)
    (z : ∀ (i : Fin k) A, P i → R A →
      (p i (F i) A).val = f i A ∧ R (f i A) ∧ (p i (F i) A).time ≤ g i)
    (A : L) (a : R A) :
    (ascending x t r e D F p A).val = Pass.up (Pass.keep P f) k le_rfl A ∧
      R (Pass.up (Pass.keep P f) k le_rfl A) ∧
      (ascending x t r e D F p A).time ≤ Pass.fee r.len P g := by
  let c (i : Fin k) := visitFee r.len + if P i then g i else 0
  suffices v : ∀ (i : Fin k) B, R B →
      (visit x t r e D F p i B).val = Pass.keep P f i B ∧ R (Pass.keep P f i B) ∧
      (visit x t r e D F p i B).time + 11 ≤ c i by
    simpa only [ascending,c,Pass.fee,Stream.set_all,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,add_assoc] using
      paid (le_refl k) R (Pass.keep P f) c v A a
  intro i B d
  have b := visit_time x t r e D F p i B
  simp only [visit_val,u i]
  simp only [u i] at b
  unfold c
  by_cases h : P i
  · rw [if_pos h,keep_true h,if_pos h]
    rw [if_pos h] at b
    obtain ⟨j,v,w⟩ := z i _ h d
    exact ⟨j,v,b.trans (Nat.add_le_add_left w _)⟩
  rw [if_neg h,keep_false h,if_neg h]
  rw [if_neg h] at b
  exact ⟨rfl,d,b⟩

end
end FastLDMI.Tier.Surface
