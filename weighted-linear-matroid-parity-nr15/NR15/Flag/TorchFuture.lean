import NR15.Flag.TorchCert
/-! Only strict ancestors and the remaining page in the current
slot require a trial update. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Tier.Fold (Slot Core Body top bot hub)
variable {q q₀ q₁ q₂ : Slot x} {p₀ : Level.Sound N x}

variable {a r₀ : Slot x} {d e : Bool} {y : Fold.Book F × ℕ × Bool}


def future (p : Level.Sound N x) (q : Slot x) (c : Bool) (r : Slot x) (d : Bool) :=
  Above p r q ∧ (r ≠ q ∨ d = true ∧ c = false)
def needed (p : Level.Sound N x) (q : Slot x) (c : Bool) (r : Slot x) (d : Bool) :=
  Above p r q ∧ (r ≠ q ∨ d = true ∨ c = false)

theorem own (p : Level.Sound N x) (q : Slot x) (c : Bool) : needed p q c q c :=
  ⟨Above.refl _ _,by cases c <;> simp⟩

theorem future.needed (h : future p₀ q c a d) : needed p₀ q c a d :=
  ⟨h.1,h.2.imp_right (fun v => Or.inl v.1)⟩

theorem future.dom (h : future p₀ q c a d) : region p₀ q c ⊆ region p₀ a d := by
  by_cases v : a = q
  · obtain ⟨r,u⟩ := h.2.resolve_left (not_not.mpr v)
    subst a d c
    exact Fold.shrink _ _
  exact (subset p₀ q c).trans ((h.1.trim v).2.trans (from_core p₀ a d))

theorem needed.dom (h : needed p₀ q c a d) : region p₀ q c ⊆ region p₀ a d := by
  by_cases v : a = q
  · subst a
    rcases h.2 with y|y|y
    · exact (y rfl).elim
    · subst d;exact subset _ _ _
    subst c;exact from_core _ _ _
  exact (future.dom (c:=c) (d:=d) ⟨h.1,.inl v⟩)

theorem needed.child (h : needed p₀ q c a d) (k : Fold.Child p₀ q r₀) :
    future p₀ r₀ e a d := by
  refine ⟨h.1.trans (Above.child k),.inl ?_⟩
  rintro rfl
  have := h.1.1
  have := k.1
  have := Fold.depth p₀ q
  omega

theorem after_now (h : needed p₀ q true a d) : future p₀ q false a d := by
  refine ⟨h.1,?_⟩
  rcases h.2 with m|m|m
  · exact Or.inl m
  · exact Or.inr ⟨m,rfl⟩
  contradiction

def active (y : Fold.Book F × ℕ × Bool) (i : ℕ) :=
  Above.test y.1 (i/2) y.2.1 &&
  (decide (i/2 ≠ y.2.1) || (decide (i%2 = 1) && !y.2.2))
def list (y : Fold.Book F × ℕ × Bool) := NR53.enumerate (active y) (2*y.1.2.1)
def audience (q : Slot x) (c : Bool) := list (Fold.book x,q.val,c)

theorem active_iff (p : Level.Sound N x) :
    active (Fold.book x,q.val,c) (code a.val d) = true ↔ future p q c a d := by
  have e : code a.val d/2 = a.val := by unfold code;split <;> omega
  have h : decide (code a.val d%2=1) = d := by cases d <;> simp [code]
  simp only [active,e,h,Above.test_ok p,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    ne_eq,Fin.val_inj,Bool.not_eq_true',future]

theorem paid_list {u : ι → Fold.Book F × ℕ × Bool} (b : Budget T)
    (h : ∀ i, ((2*(u i).1.2.1:ℕ):ℝ) ≤ T i) : Paid F u (list ∘ u) T :=
  Fixed.enumerate (show Fixed F (fun w : Fold.Book F × ℕ × Bool => 2*w.1.2.1) by circuit)
    (show Fixed F (fun w : (Fold.Book F × ℕ × Bool) × ℕ => active w.1 w.2) by circuit)
    u b h

end NR15.Flag.Aux.Torch
