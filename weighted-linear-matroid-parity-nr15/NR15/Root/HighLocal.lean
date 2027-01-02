import NR15.Root.HighSize

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR53.Phys NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {r e n : ℕ}

/-- A nonnegative pseudometric in the integer units of the physical clock. -/
structure Gap (I : Type) where
  val : I → I → ℤ
  nn : ∀ i j, 0 ≤ val i j
  self : ∀ i, val i i = 0
  symm : ∀ i j, val i j = val j i
  tri : ∀ i j k, val i k ≤ val i j + val j k

namespace Gap
variable {I J : Type}
def pull (d : Gap I) (f : J → I) : Gap J :=
  ⟨fun i j => d.val (f i) (f j),fun i j => d.nn _ _,fun i => d.self _,
    fun i j => d.symm _ _,fun i j k => d.tri _ _ _⟩

theorem congr {d : Gap I} {i j : I} (q : d.val i j = 0) (k : I) :
    d.val i k = d.val j k := by
  have a := d.tri i j k
  have b := d.tri j i k
  rw [d.symm j i] at b
  omega
end Gap

/-- Locations are proof data. A hub is in one place and each cross-hub
matrix entry has to pay for the distance between the two places. -/
structure Respects (d : Gap (Fin n)) (x : Cabinet F) : Prop where
  same : ∀ i j, currentPin n x i = currentPin n x j → d.val i j = 0
  edge : ∀ i j, entries n x i j ≠ 0 →
    d.val i j ≤ evalAt n x.1.1.1.2 i + evalAt n x.1.1.1.2 j

def Covers (d : Gap (Fin n)) (D : Prices r e) (S : Selection r) (m : Mem ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ a b : Fin n, m i.val = a.val → m j.val = b.val →
    2*D.dist i j ≤ d.val a b

def Local (D : Prices r e) (S : Selection r) (z : Depot F) :=
  ∃ d : Gap (Fin (Window.axes z)), Respects d (Branched.start z 0) ∧ Covers d D S z.1.2

def Situated (t : Stage F) (x : Digit.Frame F) :=
  Local (t.read x).dual (t.read x).live (warehouse x)

theorem local_rewrite {z : Depot F} {D : Prices r e} {S : Selection r}
    (w : Window.axes z = n) :
    Local D S z ↔ ∃ d : Gap (Fin n), Respects d (Branched.start z 0) ∧ Covers d D S z.1.2 :=
  by subst n; rfl

end NR15.Root.High
