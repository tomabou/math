import FastLDMI.Audit.Mass.Basic
import FastLDMI.Audit.History.Command

/-! # Summing the variation of consecutive states in the very same log -/

open Finset Sum
namespace FastLDMI.Audit.Mass
open CallTree Numeric Numeric.Dispatch History
noncomputable section

variable {V X K I : Type} [Fintype V] {t m R : ℕ}
    {E : Engine t m I K X} {x y : Node t m X}
    {l : List (Command E)} {q : X → V → ℤ}

def value (q : V → ℤ) := (mass q).toNat

theorem value_eq (q : V → ℤ) : (value q : ℤ) = mass q :=
  Int.toNat_of_nonneg (nonneg _)

theorem domain (q : V → ℤ) : Signed.Box q (value q) := by
  rw [value_eq]
  exact entry q

theorem value_small {q : V → ℤ} (h : Signed.Box q R) :
    value q ≤ Fintype.card V * R := by
  apply Int.ofNat_le.mp
  rw [value_eq,mass,Nat.cast_mul]
  have r := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul] at r
  exact r

theorem distance (q r : V → ℤ) : jump q r ≤ value q + value r := by
  refine Tracks.bound ⟨Equiv.refl _,?_⟩
  rintro (i|i)
  · change r i ≤ q i + ((value q + value r : ℕ) : ℤ)
    have a := abs_le.mp (domain q i)
    have b := abs_le.mp (domain r i)
    omega
  change -r i ≤ -q i + ((value q + value r : ℕ) : ℤ)
  have a := abs_le.mp (domain q i)
  have b := abs_le.mp (domain r i)
  omega

theorem add_moved {m n k b e : ℕ} (h : m ≤ k*b) (p : 1 ≤ k)
    (s : n ≤ e) : m + n ≤ k * (b + e) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add h (s.trans (Nat.le_mul_of_pos_left e p))

theorem travel_log (t : Replay E x l y)
    (h : ∀ c ∈ l, value (q c.result) ≤ 2 * value (q c.source.raw) + R) :
    value (q y.raw) + variation q l + R ≤ 8^l.length * (value (q x.raw) + R) := by
  induction t with
  | empty => simp [variation]
  | @step c l z _ ih =>
    have b : value (q c.target.raw) ≤ 2*value (q c.source.raw)+R :=
      h c (List.mem_cons_self ..)
    have k : expense q c ≤ value (q c.source.raw) + value (q c.target.raw) :=
      distance _ _
    have u := ih (fun e d => h e (List.mem_cons_of_mem _ d))
    have g := add_moved u (Nat.one_le_pow _ _ (by decide)) (le_refl (expense q c))
    have w : value (q c.target.raw)+R+expense q c ≤ 8*(value (q c.source.raw)+R) :=
      by omega
    have e : variation q (c::l) = expense q c + variation q l := rfl
    rw [e,List.length_cons,pow_succ,Nat.mul_assoc]
    refine le_trans ?_ (g.trans (Nat.mul_le_mul_left _ w))
    exact le_of_eq (by ac_rfl)


end
end FastLDMI.Audit.Mass
