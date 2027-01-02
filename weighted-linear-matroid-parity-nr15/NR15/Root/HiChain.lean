import NR15.Root.HiGraph

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Chain
variable {h g : Mem ℕ} {i j m n : ℕ}
abbrev Links := Mem ℕ × Mem ℕ

def attach (h : Mem ℕ) (i : ℕ) (s : Links) : Links :=
  (store s.1 (h i) (i+1),store s.2 i (s.1 (h i)))

def build (h : Mem ℕ) := scan ((fun _ => 0),(fun _ => 0)) (attach h)

theorem lookup (lt : i < n) : (build h n).2 i = (build h i).1 (h i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with u|rfl
    · exact (store_other _ _ u.ne).trans (ih u)
    exact store_same ..

theorem present (w : (build h n).1 j ≠ 0) :
    (build h n).1 j - 1 < n ∧ h ((build h n).1 j - 1) = j := by
  induction n with
  | zero => exact absurd rfl w
  | succ n ih =>
    by_cases e : j = h n
    · subst j;simp [build,scan,attach]
    simp only [build,scan,attach,store_other _ _ e] at w ⊢
    exact ⟨Nat.lt_succ_of_lt (ih w).1,(ih w).2⟩

def get (h : Mem ℕ) (n i l : ℕ) :=
  let b := if l = 1 then (build h n).1 (h i) else (build h n).2 i
  if l = 0 then h i else if b = 0 then i else b - 1

theorem same (lt : i < n) (ok : ∀ j < n, h j < n ∧ h (h j) = h j) (l : ℕ) :
    get h n i l < n ∧ h (get h n i l) = h i := by
  unfold get
  rw [lookup lt]
  by_cases e : l = 0
  · subst l;simp [ok _ lt]
  simp only [ite_eq_right e]
  split_ifs with b c d
  · exact ⟨lt,rfl⟩
  · exact present c
  · exact ⟨lt,rfl⟩
  · exact ⟨(present d).1.trans lt,(present d).2⟩

def Linked (h g : Mem ℕ) (n : ℕ) :=
  ∀ i < n, ∀ l < 3, g i ≤ g (get h n i l)

theorem Linked.order (p : Linked h g n) (b : m ≤ n) (lt : i < m) :
    (build h m).1 (h i) ≠ 0 ∧ g ((build h m).1 (h i) - 1) ≤ g i := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : h i = h m
    · simp only [build,scan,attach,e,store_same,Nat.add_sub_cancel]
      refine ⟨Nat.succ_ne_zero _,?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with u|rfl
      · obtain ⟨a,c⟩ := ih (by omega) u
        rw [e] at a c
        have y := p m b (2:ℕ) (by decide)
        simp [get,lookup b,a] at y
        exact y.trans c
      exact le_rfl
    simp only [build,scan,attach,store_other _ _ e]
    exact ih (by omega) (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun z => e (congrArg h z)))

theorem Linked.home (p : Linked h g n) (ok : ∀ j < n, h j < n ∧ h (h j) = h j)
    (lt : i < n) : g i = g (h i) := by
  obtain ⟨a,c⟩ := p.order le_rfl lt
  have y := p (h i) (ok i lt).1 1 (by decide)
  simp [get,(ok i lt).2,a] at y
  exact le_antisymm (p i lt 0 (by decide)) (y.trans c)

theorem paid {F : Type} [Field F] [DecidableEq F] {I : Type*} {a : I → ℕ × Mem ℕ} {T : I → ℝ}
    (b : Budget T) (l : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => build (a i).2 (a i).1) T :=
  Fixed.left.payScan ((Fixed.num 0).empty.pair (Fixed.num 0).empty)
    (b:=fun p => attach p.1.1.2 p.1.2 p.2) (by circuit) a b l

end Chain
end NR15.Root.High
