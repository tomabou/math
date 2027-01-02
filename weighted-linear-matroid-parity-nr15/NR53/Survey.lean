import NR53.PinGroup
import NR53.PreimageNames

/-! Compute row counts and the indices of large positive children by two preimage passes and a bucket pass. Another bucket distinguishes a true extension from a stationary step. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
section
open Finset Skew Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type}
  {D : Family F (Fin n) U} {R : Hubs D H} {k j : H} {i : Fin n}

section

abbrev LayoutData := (ℕ × ℕ) × Mem ℕ × Mem ℕ × Mem Bool
abbrev Survey := LayoutData × Mem Ids × Mem Ids × Mem ℕ
namespace Survey
variable (x : Survey)

def extent := x.1.1.1
def m := x.1.1.2
def old := x.1.2.1
def now := x.1.2.2.1
def live := x.1.2.2.2
def before (k : ℕ) := (x.2.1 k).1
def after (k : ℕ) := (x.2.2.1 k).1
def mixed (k : ℕ) := !(decide (x.2.2.2 k = 0))

def test (j : ℕ) : Bool :=
  decide (x.old j = j) && x.live j && decide (x.after (x.now j) < x.before j*2)
def hits := bucket x.now x.test x.extent

def keyAt (y : Mem ℕ) (j : ℕ) := if y j = 0 then x.extent else y j-1
def stays (j : ℕ) :=
  decide (x.old j = j) && x.live j && decide (x.before j = x.after j)

def counts (a : LayoutData) : Survey :=
  (a,preimages a.2.1 a.1.2,preimages a.2.2.1 a.1.2,
    bucket a.2.2.1 (fun i => !(decide (a.2.1 i = a.2.1 (a.2.2.1 i)))) a.1.1)

structure Matches (x : Survey) (R : Hubs D H) (S : Set H) (v : Fin n)
    (γ : Fin n → Bool) (flag : H → Bool) : Prop where
  shape : x = counts x.1
  len : x.extent = n
  le : x.m ≤ n
  old_at : ∀ i : Fin n, x.old i.val = (R.hub (R.ofAxis i)).val
  new_at : ∀ i : Fin n, x.now i.val = v.val ↔ R.ofAxis i ∈ S
  color : ∀ i, γ i = true ↔ i.val < x.m
  alive : ∀ k ∈ S, x.live (R.hub k).val = flag k

end Survey

end

/-! Linear-time preprocessing of all parent and child row counts and preferred addresses. -/
namespace Survey
variable {x : Survey} {S : Set H} {v : Fin n} {γ : Fin n → Bool} {flag : H → Bool}
variable {I : Type*} {T : I → ℝ} 

end Survey

end

/-! The extra bucket detects whether the current parent really gathered axes from another old component. -/
section
open scoped Classical
open Finset Skew Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type}
  {D : Family F (Fin n) U} {R : Hubs D H} {k j : H} {i : Fin n}
namespace Survey
variable {x : Survey} {S : Set H} {v : Fin n} {γ : Fin n → Bool} {flag : H → Bool}
variable {M : Finset (Fin n)} (d : Matches x R S v γ flag) (mark : ∀ i, γ i = true ↔ i ∈ M)

include d
theorem mixed_iff (p : R.ofAxis v ∈ S) : x.mixed v.val = false ↔
    {i | R.ofAxis i ∈ S} = {i | R.ofAxis i = R.ofAxis v} := by
  have e : x.2.2.2 = bucket x.now (fun i => !(decide (x.old i = x.old (x.now i)))) x.extent :=
    congrArg (fun a => a.2.2.2) d.shape
  simp only [mixed,e,Bool.not_eq_false',decide_eq_true_eq]
  rcases bucket_good x.now (fun i => !(decide (x.old i = x.old (x.now i)))) x.extent v.val with
    ⟨u,g⟩|⟨j,l,t,m,u⟩
  · refine iff_of_true u (Set.ext fun i => ?_)
    change R.ofAxis i ∈ S ↔ R.ofAxis i = R.ofAxis v
    refine ⟨fun v₀ => ?_,fun a => a.symm ▸ p⟩
    have b := (d.new_at _).mpr v₀
    have c : x.old i.val = x.old (x.now i.val) := by
      by_contra h
      exact g _ (i.isLt.trans_eq d.len.symm) (by simp [h]) b
    rw [b,d.old_at,d.old_at] at c
    simpa [R.own] using congrArg R.ofAxis (Fin.ext c)
  let i : Fin n := ⟨j,l.trans_eq d.len⟩
  have r := (d.new_at i).mp m
  refine iff_of_false (by rw [u];simp) ?_
  intro eq
  have y : R.ofAxis i = R.ofAxis v := (Set.ext_iff.mp eq i).mp r
  have a : x.old j = x.old v.val := (d.old_at i).trans
    ((congrArg (fun a => (R.hub a).val) y).trans (d.old_at v).symm)
  simp [m,a] at t

end Survey
end

end NR53.Packing
