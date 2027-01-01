import FastLDMI.Arms.TJ.Shield.Prefix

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

def spans (D : Finset V) (F : TF.Book V K n) (u : ℕ → Bool) :=
  ∀ y : Fin n → K, (∀ i, u i.val = true → y i = 0) →
    ∃ r, blank D r ∧ ∀ i, r ⬝ᵥ F.arm i = y i

theorem audit_lift (v : Audit D F u) (y : Fin n → K)
    (z : ∀ i, u i.val = true → y i = 0)
    (h : ∀ i, u i.val = true → Supp D (F.arm i)) (w : k ≤ n) :
    ∃ r, blank D r ∧ ∀ i : Fin n, i.val < k → r ⬝ᵥ F.arm i = y i := by
  induction k with
  | zero => exact ⟨0,fun _ _ => rfl,by simp⟩
  | succ k ih =>
    obtain ⟨r,a,b⟩ := ih (Nat.le_of_succ_le w)
    let p : Fin n := ⟨k,w⟩
    by_cases m : u p.val = true
    · refine ⟨r,a,?_⟩
      intro i d
      rcases (show i ≤ p from Nat.le_of_lt_succ d).eq_or_lt with rfl|e
      · rw [z _ m]
        apply sum_eq_zero
        intro i _
        by_cases e : i ∈ D
        · rw [a _ e,zero_mul]
        rw [h _ m _ e,mul_zero]
      exact b _ e
    obtain ⟨q,e,f⟩ := (v p).mp (Bool.eq_false_iff.mpr m)
    let c := (y p - r ⬝ᵥ F.arm p)/(q ⬝ᵥ F.arm p)
    refine ⟨r + c • q,fun i j => by simp [a i j,e i j],?_⟩
    intro i d
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    rcases (show i ≤ p from Nat.le_of_lt_succ d).eq_or_lt with rfl|l
    · unfold c
      rw [div_mul_cancel₀ _ f.2,add_sub_cancel]
    rw [f.1 i l,b i l,mul_zero,add_zero]

theorem realizes (v : Audit D F u) (h : ∀ i, u i.val = true → Supp D (F.arm i)) :
    spans D F u := by
  intro y z
  obtain ⟨r,a,b⟩ := audit_lift v y z h le_rfl
  exact ⟨r,a,fun _ => b _ (Fin.isLt _)⟩

theorem vanish (u : blank D r) (v : Supp D x) : r ⬝ᵥ x = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases e : j ∈ D
  · rw [u _ e,zero_mul]
  rw [v _ e,mul_zero]

def visible (n : ℕ) (u : ℕ → Bool) := univ.filter (fun i : Fin n => u i.val = false)

@[simp] theorem mem_visible : p ∈ visible n u ↔ u p.val = false := by simp [visible]

theorem visible_partition (n : ℕ) (u : ℕ → Bool) :
    (visible n u).card + (univ.filter (fun i : Fin n => u i.val)).card = n := by
  simpa [visible] using
    (card_filter_add_card_filter_not (s:=univ) (fun i : Fin n => u i.val = false))

end Shield

end
end FastLDMI.Arms.TJ
