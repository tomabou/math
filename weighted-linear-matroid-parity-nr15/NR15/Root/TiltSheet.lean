import NR15.Root.TiltRights

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c d x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


open NR15.Root.Flag
variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq F]
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {D X : Finset I}
    {f p q r : I → F} {L M N : Flag.Sequence I F} {v : Flag.Note I F}
    {W : ℕ → I → F}


def col (W : ℕ → I → F) (p : I → F) (i : ℕ) := W i ⬝ᵥ p
def probe (W : ℕ → I → F) (Q : Finset ℕ) (x : Col F) := ∑ i ∈ Q, x i • W i

theorem probe_read (W : ℕ → I → F) (Q : Finset ℕ) (x : Col F) (p : I → F) :
    probe W Q x ⬝ᵥ p = read Q x (col W p) := by
  rw [probe,sum_dotProduct]
  exact sum_congr rfl fun _ _ => smul_dotProduct _ _ _

theorem probe_eq (g : ∀ i ∈ R, col W p i = c i) (t : Q ⊆ R) (x : Col F) :
    probe W Q x ⬝ᵥ p = read Q x c :=
  (probe_read ..).trans (read_congr (fun _ _ => rfl) (fun _ e => g _ (t e)))

/-- A prefix of higher candidates; dormant inputs are zero on all
retained rows. -/
def Above (R V : Finset ℕ) (A : Columns F) (a b : Col F) (j : ℕ)
    (W : ℕ → I → F) (L : Flag.Sequence I F) :=
  ∀ v ∈ L, Vanish R (col W v.1) ∨ ∃ k ∈ V, j < k ∧ Twin V A a b j k ∧
    ∀ i ∈ R, col W v.1 i = A k i

def Agree (R V : Finset ℕ) (A B : Columns F) (a b : Col F) (j : ℕ)
    (W : ℕ → I → F) (L : Flag.Sequence I F) (E : Finset ℕ) :=
  ∀ v ∈ L, Vanish R (col W v.1) ∨ ∃ k ∈ V, j < k ∧ k ∉ E ∧
    Twin V A a b j k ∧ Twin V B a b j k ∧ ∀ i ∈ R, col W v.1 i = A k i

theorem Above.lost (g : Above R V A a b j W L) (t : Q ⊆ R)
    (u : Quiet V A a b j Q x) : Lost (probe W Q x) L := by
  intro w m
  rcases g w m with n|⟨k,d,l,z,e⟩
  · rw [probe_read]
    exact Vanish.right (fun _ h => n _ (t h)) _
  rw [probe_eq e t,u k d l z]

theorem Agree.lost (g : Agree R V A B a b j W L E) (t : Q ⊆ R)
    (u : Still V A B a b j E Q x) : Lost (probe W Q x) L := by
  intro w m
  rcases g w m with n|⟨k,d,l,n,z,h,e⟩
  · rw [probe_read]
    exact Vanish.right (fun _ h => n _ (t h)) _
  rw [probe_eq e t,u k d l n z h]

end NR15.Root.Tilt
