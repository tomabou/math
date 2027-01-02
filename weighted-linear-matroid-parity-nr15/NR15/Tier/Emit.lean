import NR15.Tier.Route

/-! Restoring a batch to the numerical axis names required by the
selector. The external table is sparse memory, with zero default. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum
open scoped Classical
variable {F : Type} [Field F]

def combine (z : ℕ → ℕ) (A : Grid F) (i n : ℕ) :=
  NR53.scan (fun _ => 0) (fun j m => store m (z j) (m (z j) + A j i)) n

theorem combine_eq (z : ℕ → ℕ) (A : Grid F) (i n : ℕ) :
    combine z A i n =
      gather F (fun j : Fin n => z j.val) (fun j => A j.val i) := by
  funext k
  rw [gather_at]
  have g : ∀ n, combine z A i n k = ∑ j ∈ Finset.range n, if z j = k then A j i else 0 := by
    intro d
    induction d with
    | zero => simp [combine,NR53.scan]
    | succ d ih =>
      rw [Finset.sum_range_succ,← ih]
      change store (combine z A i d) (z d) (combine z A i d (z d)+A d i) k = _
      by_cases e : z d = k
      · simp [e]
      · simp [store_other _ _ (Ne.symm e),e]
  exact (g n).trans (Fin.sum_univ_eq_sum_range (fun j => if z j = k then A j i else 0) n).symm

theorem relabel {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (p : I → ℕ) (q : J → I) (z : J → F) :
    gather F p (gather F q z) = gather F (p ∘ q) z := by
  change gather F p (∑ i, z i • (Pi.single (q i) 1 : I → F)) = _
  rw [map_sum]
  simp only [map_smul,gather_single]
  rfl

namespace Layout
variable [DecidableEq F] (y : Layout F)

def emit (a : Mem ℕ) : Grid F :=
  tab (fun _ => 0) y.n (fun i => combine (y.send a) y.batch.output i y.q)

namespace Numbering
variable {W : Type} [Fintype W] [DecidableEq W]
  {y} {S : Fin y.n → Labels y.x} {u : Mem Bool} (h : Numbering y S u)
  (i : Fin y.n) {K : Matrix (B y.x) W F} {f : B y.x ⊕ W → F}
  {leg : Y y.x → B y.x ⊕ W} {z : B y.x ⊕ W → ℕ} {a : Mem ℕ}
  (p : Represents y.x K f leg (locY y.x)) (t : Numbers y.x leg z a)
  {key : Labels y.x → ℤ} (greed : ∀ i, S i ∈ greedy F (family K f leg) key)

include p t greed in
theorem emit_eq (n : 0 < y.n) :
    y.emit a i.val = gather F (outlet leg z (S i)) (h.readLocal i) := by
  rw [emit,tab_in _ _ i.isLt,combine_eq]
  let X := fun r : Fin y.q => y.batch.output r.val i.val
  have e : X = gather F (h.axis i) (h.readLocal i) :=
    ((h.kernel i p).right X ((h.valid p greed n).correct i.val i.isLt).kill).symm
  change gather F (fun j : Fin y.q => y.send a j.val) X = _
  rw [e,relabel]
  exact congrArg (fun t => gather F t (h.readLocal i)) (funext (h.label i p t))

include h p t greed in
theorem realized (n : 0 < y.n) :
    ∃ c : F, c ≠ 0 ∧ (fun k => y.emit a i.val (z k+1)) = c • wanted K f leg (S i) := by
  obtain ⟨c,g,e⟩ := h.recover i p greed n
  refine ⟨c,g,?_⟩
  rw [h.emit_eq i p t greed n,e,map_smul]
  funext k
  exact congrArg (fun r => c * r) (read_out leg t.inj _ _ k)

end Numbering
end Layout
end NR15.Tier.Builder
