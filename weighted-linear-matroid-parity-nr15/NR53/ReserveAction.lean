import NR53.ReserveAdmitCost

/-! Credit for a prefix. Newly seen contacts increase only the charged candidate's degree term and the increment for already confirmed endpoints is nonnegative. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front

section
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {q' : Index} {W W' : Finset (Fin n)} {c₀ : Config F} {s₁ s₂ : Station F}

def creditAt (c : Config F) (q : Index) (L : Posted F (Fin n)) (r : ℕ) :=
  orderedCost c L + (volume q (issued L)+2*r)*(c.2.2.2+1)

theorem Submit.more (s : Submit c₀ s₁ i s₂ t) :
    More s₁.2 s₂.2 (2*amount c₀ i) := by
  rw [s.1];exact admit_more ..

theorem Submit.credit {G : Posted F (Fin n)} (s : Submit c₀ s₁ a.val s₂ t)
    (l : ¬L.used a) (u : ∀ j, G.used j ↔ j = a ∨ L.used j) :
    creditAt c₀ s₁.2 L k + receipt c₀ s₂ a.val t ≤ creditAt c₀ s₂.2 G (k+(t+1)) := by
  have h := volume_more s.more (mt issued_mem.mp l)
  rw [creditAt,creditAt,cost_insert l u,issued_more u,receipt,feeAt]
  rw [add_add_add_comm,← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem wake_credit : creditAt c₀ q L k + 1 ≤ creditAt c₀ q L (k+1) := by
  unfold creditAt
  rw [Nat.mul_succ 2,← Nat.add_assoc,add_mul _ 2,← Nat.add_assoc]
  apply Nat.add_le_add_left;omega

theorem credit_bound {d : Alarm.Record} (m : ℕ)
    (h : More (seed m d) q (2*orderedCost c₀ L)) :
    creditAt c₀ q L k ≤
    orderedCost c₀ L + (2*d.1+2*orderedCost c₀ L+2*k)*(c₀.2.2.2+1) :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (volume_le ((seed_more ..).trans h) _) _)) _

end

/-! A scan has two commands. The caller specifies the parent time for an activation. It never supplies the contact list, correction, ascent count or surviving group of a candidate. -/
section
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {C : I → Config F} {S S' : I → Station F} {L : I → ℕ} {c₁ : X → Config F}

abbrev Action := Bool × ℕ × ℕ
def enable (s : Station F) (i t : ℕ) : Station F := (activate s.1 i t,s.2)

inductive Run (c : Config F) (s : Station F) : Action → Station F → ℕ → Prop where
  | wake (i t : ℕ) : Run c s (false,i,t) (enable s i t) 1
  | send {i t : ℕ} {s' : Station F} : Submit c s i s' t →
      Run c s (true,i,0) s' (receipt c s' i t)

variable {c : Config F} {s s' : Station F} {a : Action}
theorem Run.on (d : Run c s a s' t) (e : a.1 = true) :
    ∃ l, Submit c s a.2.1 s' l ∧ t = receipt c s' a.2.1 l := by
  cases d with
  | wake => contradiction
  | send y => exact ⟨_,y,rfl⟩

end

end NR53.Reserve
