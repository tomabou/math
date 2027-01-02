import NR15.Root.Wave
import NR15.Root.Reduced

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

variable {stack : Stack} {cmd : Op}

variable {c₀ c₁ c₂ : Core F} {b₀' b₁ b₂ : ℕ}

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ b₃ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

variable {mask : Mem Bool} {v₀ : ℕ}

open NR15.Root.Flag
variable {J J₁ J₂ : Net.Plan}

variable {a₀' a₁' a₂' : Archive F} {history : Mem Receipt} {order : Mem (ℕ × ℕ)}

variable {τ : Schema}

theorem Eligible.later (a : Eligible X D σ x i) (z : Course X D x J x₁ L)
    (e : ∀ u ∈ J, u.1 < i ∧ u.2 < i) : Eligible X D σ x₁ i := by
  have g := z.start.1
  refine ⟨a.1.trans_le z.ext.later,fun m => ?_⟩
  have t := ((z.script.grow.count _).mp m).resolve_right (fun d => a.1.not_ge d.1)
  rw [z.ext.values _ t]
  refine ⟨(a.2 t).1,?_⟩
  rcases (a.2 t).2 with h|⟨p,q⟩
  · exact Or.inl ((next_link g z.done z.ext t).trans_lt h)
  have v := early_lead z (g.2.leaders_iff.mpr ⟨t,p⟩) q e
  exact Or.inr ⟨(z.done.2.leaders_iff.mp v).2,q⟩

theorem Lineup.later (a : Lineup X D σ x J₂) (z : Course X D x J₁ x₁ L)
    (e : ∀ u ∈ J₂, ∀ v ∈ J₁, v.1 < u.2 ∧ v.2 < u.2) :
    Lineup X D σ x₁ J₂ := by
  intro r m
  obtain ⟨⟨b,c⟩,d⟩ := a r m
  have h := b.after z.start.1 z.done z.script.grow c.1
  refine ⟨⟨h,c.1.trans_le z.ext.later,fun l => ?_⟩,d.later z (e _ m)⟩
  have t := ((z.script.grow.count _).mp l).resolve_right (fun w => c.1.not_ge w.1)
  rw [z.ext.values _ t]
  exact ⟨(c.2 t).1,Or.inl (h l)⟩

theorem Series.append {history' : Mem Receipt} (a : Series X D history k m x J₁ x₁ L)
    (b : Series X D history' (k+J₁.length) (m+L.length) x₁ J₂ x₂ M₀)
    (w : ∀ i < k+J₁.length, history' i = history i) :
    Series X D history' k m x (J₁++J₂) x₂ (L++M₀) := by
  induction a with
  | nil => exact b
  | @step k m x y z i j J M L g u t d s ih =>
    rw [List.cons_append,List.append_assoc]
    refine .step g u t ?_ (ih ?_ ?_)
    · rw [w _ (by simp)]
      exact d
    · rw [List.length_cons,List.length_append,length_raise] at b
      rw [show k+1+J.length=k+(J.length+1) by omega,Nat.add_assoc]
      exact b
    intro i l
    exact w i (by simp;omega)

end NR15.Root.Index
