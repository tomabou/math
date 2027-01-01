import FastLDMI.Arms.TJ.Shield.Fiber

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

def accepts (D : Finset V) (F : TF.Book V K n) (p : Fin n) :=
  ∃ r, blank D r ∧ F.starts r p

def Grade (s : Finset V) (F : TF.Book V K n) (x : V → K) :=
  ∀ Q, (∀ p, Mono s Q (F.arm p)) → Mono s Q x

def Dead (D : Finset V) (F : TF.Book V K n) (k : ℕ) (x : V → K) :=
  ∀ r, blank D r → (∀ i : Fin n, i.val < k → r ⬝ᵥ F.arm i = 0) → r ⬝ᵥ x = 0

theorem Dead.last (w : Dead D F (p.val+1) x)
    (t : blank D r) (b : F.before r p) (h : r ⬝ᵥ F.arm p = 0) : r ⬝ᵥ x = 0 := by
  apply w r t
  intro i m
  rcases (show i ≤ p from Nat.le_of_lt_succ m).eq_or_lt with rfl|y
  · exact h
  exact b i y

theorem Dead.coeff (w : Dead D F (p.val+1) x)
    (t : blank D g) (h : F.starts g p)
    (z : blank D r) (b : F.before r p) :
    r ⬝ᵥ x = ((g ⬝ᵥ x)/(g ⬝ᵥ F.arm p)) * (r ⬝ᵥ F.arm p) := by
  let a := (r ⬝ᵥ F.arm p)/(g ⬝ᵥ F.arm p)
  have u : r ⬝ᵥ F.arm p = a * (g ⬝ᵥ F.arm p) :=
    (div_mul_cancel₀ _ h.2).symm
  have l : (r - a • g) ⬝ᵥ x = 0 := by
    apply w.last (p:=p)
    · intro i m
      simp [t _ m,z _ m]
    · intro i m
      rw [sub_dotProduct,smul_dotProduct,h.1 _ m,b _ m,smul_zero,sub_zero]
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,←u,sub_self]
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero] at l
  rw [l,u,mul_left_comm,div_mul_cancel₀ _ h.2]

theorem Dead.peel (w : Dead D F (p.val+1) x)
    (u : Supp s x) (h : ∀ i, Supp s (F.arm i)) (g : Grade s F x) :
    ∃ a : K, Dead D F p.val (x - a • F.arm p) ∧
      Grade s F (x - a • F.arm p) := by
  by_cases m : accepts D F p
  · obtain ⟨r,z,b⟩ := m
    let a := (r ⬝ᵥ x)/(r ⬝ᵥ F.arm p)
    refine ⟨a,?_,?_⟩
    · intro y l e
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,w.coeff z b l e,sub_self]
    intro Q v
    by_cases eq : a = 0
    · simpa [eq] using g Q v
    obtain ⟨j,w'⟩ := deg_of (v p) (h _) b.2
    have y : retain Q j r ⬝ᵥ x ≠ 0 := by
      rw [w.coeff z b (fun i l => by simp [retain,z i l])
        (fun i l => off_retain (v _) (h _) (b.1 i l) _),w'.dot (h _)]
      exact mul_ne_zero eq b.2
    exact ((mono_retain (g Q v) u y).diff w' a).mono
  refine ⟨0,?_⟩
  rw [zero_smul,sub_zero]
  exact ⟨fun r z b => w.last z b (Classical.byContradiction fun n => m ⟨r,z,b,n⟩),g⟩

end Shield

end
end FastLDMI.Arms.TJ
