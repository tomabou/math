import WLMI.Language.Meter
import Mathlib.Data.Nat.Log

/-!
# Fair coins and finite expectations

`Source` has no constructor for arbitrary distributions. Its sample spaces are
built inductively from one fair bit. Independent product and array samples
remain uniform. The cost includes drawing each bit and assembling the tape.
-/
noncomputable section
namespace WLMI.LV
open Finset Model
variable {K X Y Ω Γ : Type} [Field K] [DecidableEq K] {l b m n : ℕ}

inductive Source : Type → Type 1
  | empty : Source Unit
  | fair : Source Bool
  | pair {Ω Γ : Type} (p : Source Ω) (q : Source Γ) : Source (Ω × Γ)
  | array {Ω : Type} (n : ℕ) (p : Source Ω) : Source (Fin n → Ω)

def Source.cost : {Ω : Type} → Source Ω → ℕ
  | _, .empty => 1
  | _, .fair => 1
  | _, .pair p q => p.cost + q.cost + 1
  | _, .array n p => 1 + n * (p.cost + 3)

def Source.bits : {Ω : Type} → Source Ω → ℕ
  | _, .empty => 0
  | _, .fair => 1
  | _, .pair p q => p.bits + q.bits
  | _, .array n p => n * p.bits

@[instance_reducible]
def Source.space : {Ω : Type} → Source Ω → Fintype Ω
  | _, .empty => inferInstance
  | _, .fair => inferInstance
  | _, .pair p q =>
    letI := p.space
    letI := q.space
    inferInstance
  | _, .array _ p =>
    letI := p.space
    inferInstance

theorem Source.size (p : Source Ω) : Nat.card Ω = 2^p.bits := by
  induction p with
  | empty => simp [Nat.card_eq_fintype_card,Source.bits]
  | fair => simp [Nat.card_eq_fintype_card,Source.bits]
  | @pair Ω Γ p q ih jh =>
    let _ := p.space
    let _ := q.space
    simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_prod,ih,jh,Source.bits,pow_add]
  | @array Ω n p ih =>
    let _ := p.space
    simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_fun,Fintype.card_fin,ih,Source.bits,Nat.mul_comm,pow_mul]

theorem Source.card (p : Source Ω) [Fintype Ω] : Fintype.card Ω = 2^p.bits := by
  rw [← Nat.card_eq_fintype_card, p.size]

structure Program (K X Y Ω : Type) [Field K] [DecidableEq K] where
  coins : Source Ω
  code : Cmd K (X × Ω) Y

def Program.run (p : Program K X Y Ω) (x : X) (w : Ω) : Y × ℕ :=
  addCost (p.coins.cost + 1) (p.code.run (x,w))

def Program.expect [Fintype Ω] (p : Program K X Y Ω) (x : X) : ℝ :=
  (∑ w : Ω, ((p.run x w).2 : ℝ)) / (Fintype.card Ω : ℝ)

theorem Program.mean_le [Fintype Ω] (p : Program K X Y Ω) (x : X) {t : ℕ}
    (h : (∑ w, (p.run x w).2) ≤ Fintype.card Ω * t) :
    p.expect x ≤ (t : ℝ) := by
  have h₀ : 0 < Fintype.card Ω := by rw [p.coins.card]; positivity
  apply (div_le_iff₀ (by exact_mod_cast h₀ : (0 : ℝ) < Fintype.card Ω)).2
  rw [mul_comm]
  exact_mod_cast h

/- The exact probability numerator, with denominator `Fintype.card Ω`. -/
open Classical in
def mass [Fintype Ω] (P : Ω → Prop) : ℕ := #{w : Ω | P w}

theorem mass_le [Fintype Ω] (P : Ω → Prop) : mass P ≤ Fintype.card Ω :=
  card_le_univ _

theorem mass_congr [Fintype Ω] {P Q : Ω → Prop} (h : ∀ w, P w ↔ Q w) :
    mass P = mass Q := congrArg mass (funext fun w => propext (h w))

theorem all_mass [Fintype Ω] (P : Ω → Prop) (l : ℕ) :
    mass (fun w : Fin l → Ω => ∀ i, P (w i)) = mass P ^ l := by
  classical
  let e : {w : Fin l → Ω // ∀ i, P (w i)} ≃ (Fin l → {w // P w}) :=
    ⟨fun w i => ⟨w.val i,w.property i⟩, fun w => ⟨fun i => (w i).val,fun i => (w i).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  unfold mass
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, Fintype.card_congr e,
    Fintype.card_fun,Fintype.card_fin]

theorem sum_bound [Fintype Ω] (cost : Ω → ℕ) (P : Ω → Prop) [DecidablePred P]
    (h : ∀ w, cost w ≤ m + (if P w then n else 0)) :
    ∑ w, cost w ≤ Fintype.card Ω * m + mass P * n := by
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  apply Nat.add_le_add_left
  have h' : mass P = #{w | P w} := by unfold mass; congr
  rw [h',← sum_filter,sum_const,smul_eq_mul]

end WLMI.LV
