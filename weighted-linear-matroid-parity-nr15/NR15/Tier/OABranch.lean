import NR15.Tier.OASeek
/-! Evaluate all coordinates for a black external row. For a white
row only the known black outputs of the black circuit are needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

abbrev Lookup (F : Type) := Local F × Bool × Mem F
def wires (x : Lookup F) :=
  if x.2.1 then Wires.complete x.1.1 else Wires.restricted x.1.1
def reads (x : Lookup F) :=
  if x.2.1 then Wires.len x.1.1 else (Wires.black x.1.1).1
def arg (x : Lookup F) (k : ℕ) :=
  if x.2.1 then k else (Wires.black x.1.1).2 k
def mark (x : Lookup F) (m : Mem F) (k : ℕ) :=
  decide (m ((wires x).2 k) ≠ 0)
def prefer (x : Lookup F) (k : ℕ) := Wires.len x.1.1 - k
def run (x : Lookup F) :=
  seek (arg x) (mark x (Wires.evaluate (wires x).1 x.2.2)) (prefer x) (reads x)

def fetch (x : Input F) (r : Local F) (n : ℕ) : Lookup F :=
  (r,shade x.1.1 n,matrix x.1.1 n)

variable {a : Input F}

theorem address (p : Valid K h e χ f ρ a) (s : Sent e h χ S A r) (i : I) (j : ℕ) :
    (∃ k < reads (fetch a r (e i)), arg (fetch a r (e i)) k = j) ↔
    j < A.length ∧ (χ i = true ∨ Wires.palette r.1 j = true) := by
  simp only [reads,arg,fetch,p.actual.color]
  cases χ i
  · simpa [support,s.size] using
      (show j ∈ support (Wires.black r.1) ↔ j ∈ _ from
        (Set.ext_iff.mp (congrArg (fun v : Finset ℕ => (v : Set ℕ)) s.dark.1) j))
  simp [s.size]

theorem norm (p : Valid K h e χ f ρ a) (s : Sent e h χ S A r) (i : I)
    (j) (t : j < A.length) (v : χ i = true ∨ Wires.palette r.1 j = true) :
    let x := fetch a r (e i)
    mark x (Wires.evaluate (wires x).1 x.2.2) j = true ↔ K i ⬝ᵥ A[j].1 ≠ 0 := by
  have l (k : I) : matrix a.1.1 (e i) (e k) = (-K i) k :=
    (p.actual.input i k).trans (p.stars.form.entry _ _)
  simp only [mark,wires,fetch,p.actual.color,decide_eq_true_eq]
  by_cases h : χ i = true
  · rw [ite_eq_left h,s.full _ _ (fun k _ => l k) _ t (Set.mem_univ _),neg_dotProduct]
    simp
  rw [ite_eq_right h,s.black _ _ (fun k _ => l k) _ t (v.resolve_left h),neg_dotProduct]
  simp

theorem skew_color (p : Graded K χ Bool.not) (s : Sent e h χ S A r)
    (i : I) (j) (t : j < A.length) (n : K i ⬝ᵥ A[j].1 ≠ 0) :
    χ i = true ∨ Wires.palette r.1 j = true := by
  by_contra! a
  apply n
  apply Finset.sum_eq_zero
  intro k _
  by_cases m : K i k = 0
  · exact mul_eq_zero_of_left m _
  apply mul_eq_zero_of_right
  by_contra v
  have q := (p i k m).symm.trans (s.color j t k v)
  simp [a.1,a.2] at q

end NR15.Tier.OA
