import GMP.Panels.Aggregate

/-!
# Same-date reversals

Use the old name of a retiring head for the new bud. The retired and tip
rows are zero on external coordinates and can be omitted. In these indices
the change of active basis is an involution. The transpose change acts on
coefficients. This verifies both independence of the visible rows and
commutation with the level projection.
-/

namespace GMP.Panels.Geometry

variable {A X V : Type}

section Change

variable [AddCommGroup V]

def project (level f : ℕ) (u : V) : V := if level = f then u else 0

variable [DecidableEq X]

def replace (g h : X) (u : X → V) : X → V :=
  fun x => u x + if x = h then u g else 0

theorem reverse_project (g h : X) (L : X → ℕ) (f : ℕ) (u : X → V)
    (level : L g = L h) :
    replace g h (fun x => project (L x) f (u x)) =
      fun x => project (L x) f (replace g h u x) := by
  funext x
  by_cases eq : x = h
  · subst x
    by_cases hf : L h = f <;> simp [replace,project,level,hf]
  · simp [replace,eq]

variable [Module Bit V]

theorem double (a : V) : a + a = 0 := by
  have two : (1 : Bit) + 1 = 0 := by decide
  simpa [add_smul] using congrArg (fun c : Bit => c • a) two

theorem restore {g h : X} (ne : g ≠ h) (u : X → V) :
    replace g h (replace g h u) = u := by
  funext x
  by_cases eq : x = h <;> simp [replace,ne,eq,add_assoc,double]

theorem undo_same_date {g h : X} (ne : g ≠ h) (L : X → ℕ) (f : ℕ) (u : X → V)
    (level : L g = L h) :
    replace g h (fun x => project (L x) f (replace g h u x)) =
      fun x => project (L x) f (u x) := by
  rw [reverse_project g h L f (replace g h u) level,restore ne]

variable [Fintype X]

theorem transpose_change (g h : X) (u : X → V) (c : X → Bit) :
    ∑ x, c x • replace g h u x = ∑ x, replace h g c x • u x := by
  simp only [replace,smul_add,add_smul,smul_ite,ite_smul,zero_smul,smul_zero,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem replace_independent {g h : X} (ne : g ≠ h) {u : X → V}
    (h₀ : LinearIndependent Bit u) : LinearIndependent Bit (replace g h u) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc x
  rw [transpose_change] at hc
  have he : replace h g c = 0 :=
    funext (Fintype.linearIndependent_iff.mp h₀ _ hc)
  rw [← restore ne.symm c,he]
  simp [replace]

omit [DecidableEq X]

/-- This also applies to any subtree unaffected by the most recent changes. -/
theorem unique_coefficients {u : X → V} (h₀ : LinearIndependent Bit u)
    {a b : X → Bit} (eq : ∑ x, a x • u x = ∑ x, b x • u x) : a = b := by
  have hz : ∑ x, (a x - b x) • u x = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,eq,sub_self]
  exact funext (fun x => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h₀ _ hz x))

theorem child_support {u : X → V} (h₀ : LinearIndependent Bit u)
    {a b : X → Bit} {c : Bit} {K : X → Prop}
    (eq : ∑ x, a x • u x = c • ∑ x, b x • u x)
    (sub : ∀ x, b x ≠ 0 → K x) : ∀ x, a x ≠ 0 → K x := by
  rw [Finset.smul_sum] at eq
  simp only [smul_smul] at eq
  have he : a = (fun x => c * b x) := unique_coefficients h₀ eq
  rw [he]
  exact fun x hx => sub x (right_ne_zero_of_mul hx)

end Change

section Sequence

variable [AddCommGroup V] [DecidableEq X]

def forward : List (X × X) → (X → V) → (X → V)
  | [], u => u
  | (g,h)::xs, u => forward xs (replace g h u)

def backward : List (X × X) → (X → V) → (X → V)
  | [], u => u
  | (g,h)::xs, u => replace g h (backward xs u)

variable [Module Bit V]

theorem undo_day {xs : List (X × X)} (L : X → ℕ) (f : ℕ) (u : X → V)
    (fresh : ∀ x ∈ xs, x.1 ≠ x.2) (levels : ∀ x ∈ xs, L x.1 = L x.2) :
    backward xs (fun x => project (L x) f (forward xs u x)) =
      fun x => project (L x) f (u x) := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨g,h⟩ := x
    rw [backward,forward,ih _ (fun y hy => fresh y (List.mem_cons_of_mem _ hy))
        (fun y hy => levels y (List.mem_cons_of_mem _ hy))]
    exact undo_same_date (fresh _ List.mem_cons_self) _ _ _ (levels _ List.mem_cons_self)

theorem forward_independent [Fintype X] {xs : List (X × X)} {u : X → V}
    (fresh : ∀ x ∈ xs, x.1 ≠ x.2) (basis : LinearIndependent Bit u) :
    LinearIndependent Bit (forward xs u) := by
  induction xs generalizing u with
  | nil => exact basis
  | cons x xs ih =>
    exact ih (fun y hy => fresh y (List.mem_cons_of_mem _ hy))
      (replace_independent (fresh _ List.mem_cons_self) basis)

end Sequence

end GMP.Panels.Geometry
