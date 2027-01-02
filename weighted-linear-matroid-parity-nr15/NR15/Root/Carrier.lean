import NR15.Root.TurnStage

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}

def addr (a n j : ℕ) := a + (n - (j + 1))

theorem addr_lo : a ≤ addr a n j := Nat.le_add_right _ _
theorem addr_hi (h : j < n) : addr a n j < a+n := by unfold addr; omega
theorem addr_inj (h : j < n) (k₀ : k < n) (d : addr a n j = addr a n k) : j = k := by
  unfold addr at d
  omega

def install (a n : ℕ) (s : Stack) (d : Mem ℕ) (V B : Mem F) :=
  NR53.scan B (fun i e => store e (addr a n (s.2 i)) (V (d (s.2 i))))

def deploy (a n : ℕ) (s : Stack) (v : Wires.Schedule F) (A B : Mem F) :=
  install a n s v.2 (evaluate v.1 A) B s.1

theorem install_on (u : Stack.Lists s T) (b : T ⊆ range n) (t : k < l) (w : l ≤ s.1)
    (d : Mem ℕ) :
    install a n s d A B l (addr a n (s.2 k)) = A (d (s.2 k)) := by
  induction l with
  | zero => omega
  | succ l ih =>
    change store (install a n s d A B l) (addr a n (s.2 l)) (A (d (s.2 l))) _ = _
    by_cases z : l = k
    · subst l
      rw [store_same]
    have zz : addr a n (s.2 k) ≠ addr a n (s.2 l) := by
      intro e
      have w₁ : k < s.1 := by omega
      exact z (u.inj (mem_range.mpr w) (mem_range.mpr w₁)
        (addr_inj (mem_range.mp (b (u.get w))) (mem_range.mp (b (u.get w₁))) e.symm))
    rw [store_other _ _ zz,ih (by omega) (by omega)]

theorem deploy_on (u : Stack.Lists s T) (b : T ⊆ range n) (t : j ∈ T) :
    deploy a n s v A B (addr a n j) = evaluate v.1 A (v.2 j) := by
  obtain ⟨k,h,rfl⟩ := u.exists t
  exact install_on u b h le_rfl _

theorem install_off (u : Stack.Lists s T) (b : ∀ j ∈ T, k ≠ addr a n j)
    (w : l ≤ s.1) (d : Mem ℕ) : install a n s d A B l k = B k := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change store (install a n s d A B l) (addr a n (s.2 l)) (A (d (s.2 l))) _ = _
    rw [store_other _ _ (b _ (u.get w)),ih (by omega)]

theorem deploy_off (u : Stack.Lists s T) (b : ∀ j ∈ T, k ≠ addr a n j) :
    deploy a n s v A B k = B k := install_off u b le_rfl _

def entire (n : ℕ) : Stack := (n,tab 0 n (fun j => j))

theorem entire_lists : Stack.Lists (entire n) (range n) := by
  refine ⟨?_,(card_range n).symm⟩
  unfold support entire; dsimp only
  ext j
  constructor
  · intro w
    obtain ⟨i,v,rfl⟩ := mem_image.mp w
    rw [tab_in _ _ (mem_range.mp v)]
    exact v
  intro w; exact mem_image.mpr ⟨j,w,tab_in _ _ (mem_range.mp w)⟩

def large (y : Wires.Result F) (a : ℕ) (A B : Mem F) :=
  deploy a (len y) (entire (len y)) (complete y) A B

def small (y : Wires.Result F) (a : ℕ) (A B : Mem F) :=
  deploy a (len y) (black y) (restricted y) A B

end NR15.Root.Carrier
