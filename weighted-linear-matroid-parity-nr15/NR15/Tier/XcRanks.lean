import NR15.Tier.XcPointer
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

local notation "R" => route root y H₀
local notation "P" => Refill.File.pile y n
variable {l' : ℕ}


def TogetherFrom (y : Refill.File F) (m : ℕ) (i j : Fin n) (a b : ℕ) :=
  level y m i + b = level y m j + a ∧
  ∀ t, a+t ≤ level y m i → pointer y m i (a+t) = pointer y m j (b+t)

theorem pairing (q : RunsTo (R) color m) (e : k < m)
    (x : i ∈ area n y.tape k) (v : j ∈ area n y.tape k) :
    TogetherFrom y m i j (level y (k+1) i) (level y (k+1) j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|b
    · refine ⟨add_comm _ _,?_⟩
      intro t v₁
      obtain rfl : t = 0 := by omega
      rw [add_zero,add_zero,pointer_grows x,pointer_grows v]
    obtain ⟨a,p⟩ := ih (fun j d => q j (Nat.lt_succ_of_lt d)) b
    have u : i ∈ area n y.tape m ↔ j ∈ area n y.tape m :=
      ⟨nested (R) q b.le (Nat.lt_succ_self _) x v,nested (R) q b.le (Nat.lt_succ_self _) v x⟩
    have g : level y (m+1) i + level y (k+1) j =
        level y (m+1) j + level y (k+1) i := by
      by_cases h : i ∈ area n y.tape m
      · rw [level_add h,level_add (u.mp h)];omega
      rw [level_idle h,level_idle (mt u.mpr h),a]
    refine ⟨g,?_⟩
    intro t d
    by_cases h : level y (k+1) i + t ≤ level y m i
    · rw [pointer_frozen h,pointer_frozen (i:=j) (by omega),p t h]
    have f : i ∈ area n y.tape m := by
      by_contra r
      rw [level_idle r] at d
      omega
    have l₁ := level_add f
    have l₂ := level_add (u.mp f)
    rw [show level y (k+1) i+t = level y (m+1) i by omega,
      show level y (k+1) j+t = level y (m+1) j by omega,
      pointer_grows f,pointer_grows (u.mp f)]

theorem height_order (q : RunsTo (R) color m) (e : k < o) (b : o < m)
    (x : i ∈ area n y.tape k) (v : j ∈ area n y.tape o)
    (s : (y.flags k).1 = (y.flags o).1) :
    level y m j + level y (k+1) i < level y m i + level y (o+1) j := by
  have g : (R).top k = (R).top o := by
    change Old.pin n y.tape k = Old.pin n y.tape o
    unfold Old.pin
    change (y.tape.2.1.2 k).1 = (y.tape.2.1.2 o).1 at s
    simp only [s]
  have d := (q k (e.trans b)).held
  have h : i ∈ area n y.tape o :=
    nested (R) q e.le b d x (g.symm ▸ (q _ b).held)
  have a := (pairing q b h v).1
  have u : level y (k+1) i ≤ level y o i := level_mono y i e
  have := level_add h
  omega

end NR15.Radius
