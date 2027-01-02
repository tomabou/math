import NR15.Retest.Invoice

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}
variable {o L K J : Mem ℕ} {hit : ℕ → ℕ → Bool} {Y₀ : Type} {y : Y}
  {z : Z} {B : Mem Bool}
variable {b₀ : ℕ → ℕ → Bool}
variable {A : Test F Y} {α β γ δ τ : ℝ}
variable {pay : Row (Request X) Y} {v₀ v₁ : Job X} {σ : Setup X}

def total (S : Finset ℕ) (w o : Mem ℕ) := load S (real w o)
def amount (n h u v M : ℕ) := ((10*(n+M+1) : ℕ) : ℝ) * (↑(h+u+v+1) : ℝ)

structure Ready (S H : Finset ℕ) (w o : Mem ℕ) (hit : ℕ → ℕ → Bool)
    (R : Probe F X) (A : Test F Y) (pay : Row (Request X) Y) (σ : Setup X) (τ : ℝ) : Prop where
  int : Interval S σ.2.1.2.1 w (size σ) σ.1.2.1 σ.1.2.2
  shape : w = σ.2.1.1
  dag : SetUp S H w (R.edge σ.2.2) (size σ) σ.1.1.2 1 σ.2.1.2.2
  valid : Results S w (R.edge σ.2.2) hit o
  cheap : amount (size σ) σ.1.1.2 (R.width σ.2.2) 0 (total S w o) ≤ τ
  supply : ∀ t, 0 < t → ∀ p L, Good S o L → Limit S w t p →
    count S L w t p ≤ size σ + 2*total S w o →
    ∃ y b, pay ((σ,t,L),p) y b ∧ b ≤ τ ∧
      amount (size σ) σ.1.1.2 (R.width σ.2.2) (A.width y) (total S w o) ≤ τ ∧
      Supplied S w (R.edge σ.2.2) hit t p L (A.value y)

def Works (S : Finset ℕ) (w o : Mem ℕ) (t : ℕ) (L : Mem ℕ) :=
  Good S o L ∧ load (rest S L) w ≤ t*(2*total S w o)

def Accurate (S : Finset ℕ) (w o : Mem ℕ) (e : ℕ → ℕ → ℕ) (L : Mem ℕ)
    (t : ℕ) (p : Mem ℕ) :=
  ∀ {K : Mem ℕ} {hit}, Results S w e hit o → Good S o K → rest S K ⊆ rest S L →
    Exhaust S w t p K → Read S w e hit t p K → Works S w o (halve t) K

theorem Grant.next (D : DAG S H w e) (t₀ : 1 < t)
    (r : Grant S w e (rest S L) t p (total S w o)) :
    Accurate S w o e L t p := by
  intro K hit g G y v f
  refine ⟨G,(r.budget y (f.future D r.trail v G g)).trans ?_⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (show t ≤ halve t * 2 by unfold halve;split <;> omega)

theorem last : Accurate S w o e L 1 w := by
  intro K hit g G y v f
  refine ⟨G,?_⟩
  rw [v.final];simp [load]

theorem amount_le (l : i ≤ n) : rate h u i M ≤ amount n h u 0 M := by
  rw [rate,amount];push_cast
  have := (show (i:ℝ) ≤ n by exact_mod_cast l)
  nlinarith

theorem played_le : played n (n+2*M) u v ≤ amount n h u v M := by
  rw [played,amount];push_cast;nlinarith

theorem amount_pos : (n:ℝ)+1 ≤ amount n h u v M := by
  rw [amount];push_cast;nlinarith


end NR15.Sponsor
