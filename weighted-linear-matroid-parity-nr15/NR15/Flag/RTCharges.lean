import NR15.Flag.RTCheckpoint
import NR15.Tier.XrCoating

/-! The level intervals can equally be read from the top. This avoids
reconstructing the absolute ages after a leaf pair is peeled. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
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


variable {S A : Finset (Fin n)} {t g d₀ : ℤ}

def signature (S : Finset (Fin n)) (L : Set (Fin n)) := S.filter (· ∈ L)

def front (u : Route F n Y) (m : ℕ) (i : Fin n) (k : ℕ) :=
  u.price k (u.top k) - crown u m i k

def interval (u : Route F n Y) (m : ℕ) (i : Fin n) (k : ℕ) :=
  Icc (front u m i k) (front u m i k + 2 * (u.dur k:ℤ))

def targets (u : Route F n Y) (m : ℕ) (i : Fin n)
    (S A : Finset (Fin n)) (g : ℤ) :=
  (range m).filter (fun k => signature S (u.zone k) = A ∧ g ≤ crown u m i (k+1))

def hits (u : Route F n Y) (m : ℕ) (i : Fin n)
    (S A : Finset (Fin n)) (g t : ℤ) :=
  overlap (targets u m i S A g) (interval u m i) t

theorem hits_mem : k ∈ hits u m i S A g t ↔
    k < m ∧ signature S (u.zone k) = A ∧ g ≤ crown u m i (k+1) ∧
      front u m i k ≤ t ∧ t ≤ front u m i k + 2 * (u.dur k:ℤ) := by
  simp only [hits,overlap,targets,interval,mem_filter,mem_range,mem_Icc,and_assoc]

theorem live (v : i ∈ A) (e : signature S L = A) : i ∈ L :=
  (mem_filter.mp (show i ∈ signature S L from e.symm ▸ v)).2

open Wedge.Spin.Fold
variable {a₀ b₀ c₀ : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}

def costAt (i : Fin n) (S A : Finset (Fin n)) (g t h : ℤ)
    (a : Slip F (Fin n)) : ℕ :=
  if ¬Tiny a.domain ∧ i ∈ a.domain ∧ signature S a.domain = A ∧
      g ≤ h ∧ a.bottom - h - a.width ≤ t ∧ t ≤ a.bottom - h + a.width then 1 else 0

def added (i : Fin n) (a : Slip F (Fin n)) : ℤ :=
  if ¬Tiny a.domain ∧ i ∈ a.domain then a.width else 0

def charges (i : Fin n) (S A : Finset (Fin n)) (g t : ℤ) :
    ℤ → List (Slip F (Fin n)) → ℕ
  | _, [] => 0
  | h, a::xs => costAt i S A g t h a + charges i S A g t (h+added i a) xs

theorem tiny_cost (v : Tiny a₀.domain ∨ i ∉ a₀.domain) :
    charges i S A g t d₀ (a₀::xs) = charges i S A g t d₀ xs := by
  rw [charges,costAt,added]
  rcases v with v|v <;> simp [v]

theorem filtered (i : Fin n) (S A : Finset (Fin n)) (g t d₀ : ℤ)
    (xs : List (Slip F (Fin n))) :
    charges i S A g t d₀ (broad xs) = charges i S A g t d₀ xs := by
  induction xs generalizing d₀ with
  | nil => rfl
  | cons a xs ih =>
    by_cases r : Tiny a.domain
    · rw [tiny_cost (.inl r)]
      simpa [broad,tiny,r] using ih d₀
    rw [show broad (a::xs) = a::broad xs by simp [broad,tiny,r]]
    rw [charges,charges,ih]

theorem fused (e : Joins a₀ b₀) (p : a₀.bottom = b₀.bottom + b₀.width)
    (q : 0 ≤ a₀.width) :
    charges i S A g t d₀ (Fold.joined a₀ b₀::xs) ≤
      charges i S A g t d₀ (a₀::b₀::xs) := by
  rw [charges,charges,charges]
  have u : added i (Fold.joined a₀ b₀) = added i a₀ + added i b₀ := by
    by_cases v₀ : ¬Tiny b₀.domain ∧ i ∈ b₀.domain
    · have j : ¬Tiny a₀.domain ∧ i ∈ a₀.domain := e.2.symm ▸ v₀
      exact (ite_eq_left v₀).trans (by rw [added,added,ite_eq_left j,ite_eq_left v₀,add_comm];rfl)
    have j : ¬(¬Tiny a₀.domain ∧ i ∈ a₀.domain) := e.2.symm ▸ v₀
    rw [added,added,added,ite_eq_right v₀,ite_eq_right j,zero_add]
    exact ite_eq_right v₀
  rw [u,←add_assoc,←add_assoc]
  apply Nat.add_le_add_right
  rw [costAt,costAt,costAt]
  simp only [Fold.joined,e.2,p,added]
  split_ifs <;> first | omega | grind


end NR15.Flag.RT
