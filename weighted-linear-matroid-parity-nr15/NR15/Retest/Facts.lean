import NR15.Retest.Stable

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

/-- A column with a known result and all the inputs that it needs
already in the table. -/
def Clear (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (hit : ℕ → ℕ → Bool)
    (t : ℕ) (p L : Mem ℕ) (i : ℕ) :=
  (t*w i ≤ p i → L i ≠ 0) ∧
  (L i ≤ 1 → ∀ k < want w t p i, look e hit L i k = false)

def Before (S : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (hit : ℕ → ℕ → Bool)
    (t : ℕ) (p L : Mem ℕ) (i : ℕ) := ∀ j ∈ S, j < i → Clear w e hit t p L j

theorem Before.known (D : DAG S H w e) (r : Trail S w e t p) (G : Good S o L)
    (z : Before S w e hit t p L i) (v : i ∈ S) (u : k < w i) (b : k < top t p i) :
    look e hit L i k = sees e hit o i k :=
  G.exact D v u (fun x => (z _ (D.step _ v _ u x).1 (D.step _ v _ u x).2.1).1 (r i v k b x))

theorem Before.first (D : DAG S H w e) (r : Trail S w e t p) (G : Good S o L)
    (z : Before S w e hit t p L i) (g : Results S w e hit o) (v : i ∈ S)
    (u : k ≤ top t p i) (no : ∀ j < k, look e hit L i j = false) (y : o i ≠ 0) :
    k < o i := by
  obtain ⟨j,l⟩ := Nat.exists_eq_succ_of_ne_zero y
  by_contra! m
  have p₀ : j < k := by omega
  have y₀ := z.known D r G v (show j < w i by have := g.le _ v; omega) (p₀.trans_le u)
  exact Bool.false_ne_true ((no _ p₀).symm.trans (y₀.trans (g.yes _ v j l)))

theorem Good.set (u : Good S o L) (v : k = 0 ∨ k = o i+1) :
    Good S o (store L i k) := by
  intro j a
  by_cases g : j = i
  · subst j; rw [store_same];exact v.resolve_left
  rw [store_other _ _ g];exact u _ a

theorem look_same (D : DAG S H w e) (v : j ∈ S) (l : j ≤ i) (y : k < w j) :
    look e hit (store L i m) j k = look e hit L j k := by
  unfold look;split
  · rfl
  next z => rw [store_other _ _ ((D.step _ v _ y z).2.1.trans_le l).ne]

theorem Before.add (D : DAG S H w e) (z : Before S w e hit t p L i)
    (done : i ∈ S → (t*w i ≤ p i → m ≠ 0) ∧
      (m ≤ 1 → ∀ k < want w t p i, look e hit L i k = false)) :
    Before S w e hit t p (store L i m) (i+1) := by
  intro j g l
  have h₀ (k) (u : k < want w t p j) :=
    look_same (hit:=hit) (L:=L) (m:=m) D g (show j ≤ i by omega)
      (u.trans_le (min_le_left ..))
  unfold Clear
  by_cases eq : j = i
  · subst j;rw [store_same]
    exact ⟨(done g).1,fun a k y => (h₀ k y).trans ((done g).2 a _ y)⟩
  rw [store_other _ _ eq]
  have j₀ := z j g (by omega)
  exact ⟨j₀.1,fun a k y => (h₀ _ y).trans (j₀.2 a _ y)⟩


end NR15.Sponsor
