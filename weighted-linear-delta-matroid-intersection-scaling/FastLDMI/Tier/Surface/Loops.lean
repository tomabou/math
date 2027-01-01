import FastLDMI.Tier.Surface.Ascending

/-! # Three successive metered loops compute the partial run -/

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


def down (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k) :=
  Pass.run true t r e D F (before e)

def free (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (o : Adapt.Output K k m) :=
  ascending true t r e D F (localAct e o)

def bound (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (o : Adapt.Output K k m) [DecidableEq K] :=
  ascending false t r e D F (fullAct e o)

def fee (t : Policy) (m k : ℕ) :=
  3+k*visitFee m+k*localFee m t.threshold

omit [DecidableEq V] [Fintype V] [Field K] in
theorem fee_le (t : Policy) (m k : ℕ) (P : Fin k → Prop) [DecidablePred P] :
    Pass.fee m P (fun _ => localFee m t.threshold) ≤ fee t m k := by
  apply Nat.add_le_add_left
  trans ∑ _ : Fin k, localFee m t.threshold
  · apply sum_le_sum; intro i v; split; exact le_rfl; exact Nat.zero_le _
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem down_spec (d : Regular t F) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (a : Alt P) :
    (down t r e D F P).val = Pass.down (backward t e D F) k le_rfl P ∧
      Alt (Pass.down (backward t e D F) k le_rfl P) ∧ (down t r e D F P).time ≤ fee t m k := by
  obtain ⟨⟨x,y⟩,b⟩ := Pass.run_spec true (P:=idle t e D F) t r e D F (before e)
    (fun _ A B => A = B ∧ Alt B) (localPrior e F) (fun _ => localFee m t.threshold)
    (fun _ => by simp [serves]) (fun _ _ _ _ b => b) (by
      rintro i _ B v ⟨rfl,z⟩
      exact ⟨⟨before_val e F i z,localPrior_alt e (d.good i) z⟩,before_time e F v.1 _⟩)
    P P ⟨rfl,a⟩
  rw [axis_length r e] at b
  exact ⟨x,y,b.trans (fee_le ..)⟩

def alternating (p : Contact.State K m) := Alt p.1

theorem free_spec (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (o : Adapt.Output K k m) {p : Contact.State K m} (a : Alt p.1) :
    (free t r e D F o p).val = Pass.up (restricted t e D F o) k le_rfl p ∧
      alternating (Pass.up (restricted t e D F o) k le_rfl p) ∧
      (free t r e D F o p).time ≤ fee t m k := by
  obtain ⟨x,y,b⟩ := ascending_spec true (P:=idle t e D F) t r e D F (localAct e o)
    alternating (localNote e F o) (fun _ => localFee m t.threshold)
    (fun _ => by simp [serves]) (fun i A v z => ⟨localAct_val e F o i z,
      localPost_alt e F o i z,localAct_time e F o v.1 A⟩) p a
  rw [axis_length r e] at b
  exact ⟨x,y,b.trans (fee_le ..)⟩

variable [DecidableEq K]

theorem bound_spec (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (o : Adapt.Output K k m) {p : Contact.State K m} (a : Alt p.1) :
    (bound t r e D F o p).val = Pass.up (Contact.active t e D F o) k le_rfl p ∧
      (bound t r e D F o p).time ≤ Pass.fee m (live t e D F) (fullFee t o) := by
  obtain ⟨x,_,b⟩ := ascending_spec false (P:=live t e D F) t r e D F (fullAct e o)
    alternating (note e F o) (fullFee t o)
    (fun _ => by simp [serves]) (fun i A v z => ⟨fullAct_val e F o i z,
      post_alt z o i,fullAct_time e F o v.1 A⟩) p a
  rw [axis_length r e] at b
  exact ⟨x,b⟩

end
end FastLDMI.Tier.Surface
