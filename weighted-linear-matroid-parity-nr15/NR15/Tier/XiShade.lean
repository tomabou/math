import NR15.Tier.XeTotal
import NR15.Tier.WuPrefix
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ}
  {Y'' : Type} {u'' : Route F n Y''}


def tonesOf (c : Fin n → Bool) (b : Bool) := univ.filter (fun i => c i = b)

theorem sum_tone (r : Row u color o) (a : Bool) :
    ∑ i ∈ tonesOf color a, u.price (o+1) i =
      (∑ i ∈ tonesOf color a, u.price o i) -
      (∑ i ∈ tonesOf color a, if i ∈ u.zone o then (u.dur o:ℤ) else 0) +
      if color (u.top o) = a then 2*(u.dur o:ℤ) else 0 := by
  have d : (if color (u.top o) = a then 2*(u.dur o:ℤ) else 0) =
      ∑ i ∈ tonesOf color a, if u.top o = i then 2*(u.dur o:ℤ) else 0 := by
    simp [tonesOf]
  rw [d,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [r.costs]
  by_cases h : u.top o = i
  · subst i
    simp only [r.held,ite_true,stretch]
    omega
  by_cases e : i ∈ u.zone o
  · simp [e,stretch,h,Ne.symm h]
  simp [e,h]

theorem shade (q : RunsTo u color m) (r : RunsTo u' color m)
    (z : ∀ k < m, u.zone k = u'.zone k)
    (w : ∀ k < m, u.dur k = u'.dur k)
    (b : u.price 0 = u'.price 0)
    (d : ∀ k ≤ m, ∃ D, Retie.Between color (u.price k) (u'.price k) (u.basis k) (u'.basis k) D) :
    (∀ k < m, color (u.top k) = color (u'.top k)) ∧
    ∀ a, ∑ i ∈ tonesOf color a, u.price m i = ∑ i ∈ tonesOf color a, u'.price m i := by
  induction m with
  | zero => exact ⟨fun _ e => (Nat.not_lt_zero _ e).elim,by rw [b];intro;rfl⟩
  | succ m ih =>
    obtain ⟨r₁,s⟩ := ih (fun k e => q k (Nat.lt_succ_of_lt e))
      (fun k e => r k (Nat.lt_succ_of_lt e))
      (fun k e => z k (Nat.lt_succ_of_lt e))
      (fun k e => w k (Nat.lt_succ_of_lt e)) (fun k e => d k (Nat.le_succ_of_le e))
    have a := q m (Nat.lt_succ_self _)
    have c := r m (Nat.lt_succ_self _)
    have z₀ := z m (Nat.lt_succ_self _)
    have w₀ := w m (Nat.lt_succ_self _)
    have y : color (u.top m) = color (u'.top m) := by
      obtain ⟨D,g⟩ := d _ le_rfl
      have l : ∑ i ∈ tonesOf color (color (u.top m)), u.price (m+1) i ≤
          ∑ i ∈ tonesOf color (color (u.top m)), u'.price (m+1) i := by
        apply sum_push g.unit
        · intro i j h
          simp only [tonesOf,mem_filter,mem_univ,true_and,g.shade i j h]
        exact fun i j _ => g.keep i j
      by_contra f
      rw [sum_tone a,sum_tone c,ite_eq_left rfl,ite_eq_right (Ne.symm f),z₀,w₀,s] at l
      have := c.positive
      omega
    refine ⟨?_,fun v => ?_⟩
    · intro k h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|e
      · exact y
      exact r₁ _ e
    rw [sum_tone a,sum_tone c,s,z₀,w₀,y]

end NR15.Radius
