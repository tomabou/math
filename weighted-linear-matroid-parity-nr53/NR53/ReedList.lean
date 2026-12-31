import NR53.GustList
import NR53.BundleListCore

/-! Collect the degree list, the insertion queue and the opening roots into one indexed list without repetition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}

open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}

variable {M : I → Splice.Manual F} {V₀ : I → Mem Recall.Label} {A₀ : I → Reserve.Header}
  {W₀ : I → Bool}

open Reserve.Bundle
def union3 (a b d : Ids) := full (full (full Reserve.blank a) b) d

theorem union3_exact (a b d : Ids) : Exact (union3 a b d) :=
  full_exact (full_exact (full_exact blank_exact _) _) _

theorem union3_hit (a b d : Ids) (i : ℕ) :
    hit (union3 a b d) i ↔ (occurs a i ∨ occurs b i) ∨ occurs d i := by
  rw [union3,full_hit (full_exact (full_exact blank_exact a) b),full_hit (full_exact blank_exact a)]
  exact or_congr (or_congr ((clear_gather ..).trans (and_iff_left rfl)) Iff.rfl) Iff.rfl

theorem full_bound {a : Reserve.Shelf} (h : Exact a) (d : Ids) :
    (full a d).1.1 ≤ a.1.1+d.1 :=
  (gather_spec (fun _ => true) h d).2.1

theorem union3_bound (a b d : Ids) : (union3 a b d).1.1 ≤ a.1+b.1+d.1 := by
  have x := full_bound blank_exact a
  change _ ≤ 0+a.1 at x
  rw [zero_add] at x
  exact (full_bound (full_exact (full_exact blank_exact a) b) d).trans
    (Nat.add_le_add_right ((full_bound (full_exact blank_exact a) b).trans
      (Nat.add_le_add_right x _)) _)

theorem paid_full {Z : I → Reserve.Shelf} (h : Budget T) (b : Paid F r Z T) (u : Paid F r D T)
    (l : ∀ i, ((D i).1:ℝ) ≤ T i) : Paid F r (fun i => full (Z i) (D i)) T := by
  have v : Budget (fun _ : I => (1:ℝ)) := fun _ => le_rfl
  exact Reserve.paid_gather (V:=fun _ => 1) (f:=fun _ _ => true)
    b u h v (fun i => by rw [mul_one];exact l i)
    ((Fixed.bit true).paid _ (fun _ => le_rfl))

theorem paid_union3 {A B : I → Ids} (h : Budget T)
    (a : Paid F r A T) (b : Paid F r B T) (d : Paid F r D T)
    (x : ∀ i, ((A i).1:ℝ) ≤ T i) (y : ∀ i, ((B i).1:ℝ) ≤ T i)
    (z : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F r (fun i => union3 (A i) (B i) (D i)) T :=
  paid_full h (paid_full h (paid_full h (Reserve.fixed_blank.paid _ h) a x) b y) d z

end NR53.Reserve.Strand
