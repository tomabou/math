import NR15.Tier.XcAge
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


/-- At time h on axis i, the current component is increasing the price of i. -/
def Employed (u : Route F n Y) (m : ℕ) (i : Fin n) (t : ℕ) :=
  ∃ k < m, Age u i k (t:ℤ) ∧ u.top k = i

def minutes (u : Route F n Y) (m : ℕ) (i : Fin n) :=
  ∑ t ∈ range (u.tall m i).toNat, if Employed u m i t then (1:ℤ) else 0

theorem duration_nonneg (u : Route F n Y) (m : ℕ) (i : Fin n) : 0 ≤ u.tall m i :=
  le_trans (by simp [Route.tall] : 0 ≤ u.tall 0 i) (tall_increasing u i (Nat.zero_le _))

theorem generated (x : (t:ℤ) < u.tall m i) :
    Employed u (m+1) i t ↔ Employed u m i t := by
  constructor
  · rintro ⟨k,e,y,h⟩
    exact ⟨k,lt_of_le_of_ne (Nat.le_of_lt_succ e) (by
      rintro rfl
      exact x.not_ge y.start),y,h⟩
  rintro ⟨k,e,y,h⟩
  exact ⟨k,Nat.lt_succ_of_lt e,y,h⟩

theorem generated_new (l : u.tall m i ≤ (t:ℤ)) (h : (t:ℤ) < u.tall (m+1) i) :
    Employed u (m+1) i t ↔ u.top m = i := by
  have c : i ∈ u.zone m := by
    by_contra q
    rw [u.tall_next,ite_eq_right q,add_zero] at h
    exact h.not_ge l
  constructor
  · rintro ⟨k,e,y,b⟩
    rwa [← y.unique (k:=k) (o:=m) ⟨c,l,h⟩]
  exact fun b => ⟨m,Nat.lt_succ_self _,⟨c,l,h⟩,b⟩

theorem minutes_next :
    minutes u (m+1) i = minutes u m i +
      (if u.top m = i then u.tall (m+1) i - u.tall m i else 0) := by
  have e : u.tall m i ≤ u.tall (m+1) i := tall_increasing u i (Nat.le_succ m)
  have p := duration_nonneg u m i
  rw [minutes,minutes,← sum_range_add_sum_Ico _ (Int.toNat_le_toNat e)]
  congr 1
  · apply sum_congr rfl
    intro t a
    exact if_congr (generated (by have := mem_range.mp a;omega)) rfl rfl
  rw [sum_congr (s₂:=Ico (u.tall m i).toNat (u.tall (m+1) i).toNat)
    (g:=fun _ => if u.top m = i then (1:ℤ) else 0) rfl (by
      intro t a
      obtain ⟨b,d⟩ := mem_Ico.mp a
      exact if_congr (generated_new (by omega) (by omega)) rfl rfl)]
  split <;> simp only [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,mul_zero] <;> omega

theorem minutes_total (r : RunsTo u color m) :
    2*minutes u m i + u.price 0 i = u.price m i + u.tall m i := by
  induction m with
  | zero => simp [minutes,Route.tall]
  | succ m ih =>
    have y := ih (fun k a => r k (Nat.lt_succ_of_lt a))
    have t := r m (Nat.lt_succ_self _)
    rw [minutes_next,t.costs,u.tall_next]
    by_cases g : u.top m = i
    · subst i
      rw [ite_eq_left rfl,ite_eq_left t.held,ite_eq_left t.held,stretch,ite_eq_left rfl]
      omega
    rw [ite_eq_right g]
    by_cases b : i ∈ u.zone m
    · rw [ite_eq_left b,ite_eq_left b,stretch]
      split <;> omega
    rw [ite_eq_right b,ite_eq_right b]
    omega

end NR15.Radius
