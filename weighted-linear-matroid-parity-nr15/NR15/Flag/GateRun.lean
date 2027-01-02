import NR15.Flag.GateLift

/-! Sufficient linear properties of an ordered local reading for LF5.
They involve statements in the input vector space and the actual
responses to side choices, before the parent pivot is removed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j : J} {x y z : N → F} {b : F}

variable [Fintype H]

structure Run (o : C → H) (stem : H → N) (v : C → N → F)
    (start : Dual F (N → F)) (hub : N) (arm : J → N → F)
    (A : Wedge.Form F (N → F)) where
  n : ℕ
  source : ℕ → J
  before : ℕ → Submodule F (N → F)
  correction : ℕ → N → F
  coeff : ℕ → F
  active : ∀ i < n, coeff i ≠ 0
  independent : ∀ i < n, correction i ∉ before i
  fresh : ∀ i < n, arm (source i) ∉ before i ⊔ Submodule.span F {correction i}
  last : ∀ i < n, ∀ a : Choice o, Heavy.update A start hub (used stem v a)
    (arm (source i)) ∈ advance (before i) (arm (source i)) (coeff i) (correction i)
  between : ∀ i, i+1 < n →
    advance (before i) (arm (source i)) (coeff i) (correction i) ≤ before (i+1)
  unused : ∀ i, i+1 < n →
    arm (source (i+1)) ∉ before (i+1) ⊔ Submodule.span F {correction i,correction (i+1)}
  changes : ∀ i, i+1 < n → ∀ a : F, correction (i+1) - a • correction i ∉ before (i+1)

namespace Run
variable (r : Run o stem v start hub arm A)

def post (i : ℕ) :=
  advance (r.before i) (arm (r.source i)) (r.coeff i) (r.correction i)

theorem mono {i j : ℕ} (b : i ≤ j) (m : j < r.n) : r.post i ≤ r.post j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le b with eq|lt
    · exact eq ▸ le_rfl
    exact (ih (by omega) (by omega)).trans (first (r.between j m))

local notation "s" => direct o stem v start hub arm

def shift (i : ℕ) (m : i+1 < r.n) :
    (s).Shift (r.source i) (r.source (i+1)) (tests (r.post i)) (tests (r.post (i+1))) where
  x := r.correction i
  y := r.correction (i+1)
  cx := -r.coeff i
  cy := -r.coeff (i+1)
  before := tests (r.before (i+1))
  reuse := fun _ h _ k => h _ (r.mono (Nat.le_succ _) m k)
  post := fun _ h _ k => h _ (Submodule.mem_sup_left k)
  old := fun _ h => relation (U:=r.before i)
    (fun _ k => h _ (r.mono (Nat.le_succ _) m k))
  new := fun _ h => relation h
  lift := extend (r.unused i m) _
  changes := Setting.independent (r.changes i m)

def sequence : (s).Sequence A where
  n := r.n
  arm := r.source
  post := fun i => tests (r.post i)
  failed := fun _ h _ k a => k _ (r.last _ h a)
  visible := by
    intro i h
    apply Setting.visible
    · simpa only [Set.insert_eq_of_mem (Set.mem_singleton _)] using r.fresh i h
    · exact r.independent i h
    exact r.active i h
  shift := r.shift

end Run
end NR15.Flag.Pf.Tag.Setting
