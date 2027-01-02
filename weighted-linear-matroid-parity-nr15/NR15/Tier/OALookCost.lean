import NR15.Tier.OAChoose
/-! Bill a scheduled dot-product query and the first-hit scan. -/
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

def Cost (x : Lookup F) (t : ℝ) :=
  1 ≤ t ∧ ((wires x).1.1:ℝ) ≤ t ∧ (reads x:ℝ) ≤ t

theorem pay_run {J : Type} {a : J → Lookup F} {t : J → ℝ}
    (h : ∀ i, Cost (a i) (t i)) : Paid F a (fun i => run (a i)) t := by
  have u : Budget t := fun i => (h i).1
  let p := fun x : Lookup F => ((wires x).1,x.2.2)
  let v := fun x : Lookup F => Wires.evaluate (p x).1 (p x).2
  have y : Paid F a (fun i => v (a i)) t := by
    apply ((show Fixed F p by unfold p; circuit).paid a u).seq
    exact Wires.paid_evaluate u (fun i => (h i).2.1)
  let g := fun z : ((Lookup F × Mem F) × ℕ) × Index =>
    let x := z.1.1.1
    let k := arg x z.1.2
    take (mark x z.1.1.2 k) (prefer x) z.2 k
  let n := fun z : Lookup F × Mem F => reads z.1
  let d := fun _ : Lookup F × Mem F => ((false,0) : Index)
  apply (Paid.input.pair y).seq
  have w : Fixed F g := by unfold g; circuit
  exact payScan (show Fixed F n by unfold n; circuit) (show Fixed F d by unfold d; circuit)
    w u (fun i => (h i).2.2)

variable {Z₀ : ℝ} {b : ℕ} {a : Input F}

theorem cost_black (w : Bound r Z₀ n b q) (v : 1 ≤ Z₀) (s : 0 < n) (m : ℕ)
    (g : shade a.1.1 m = true) : Cost (fetch a r m) (n * Z₀) := by
  have p : (1:ℝ) ≤ n := by exact_mod_cast s
  have j := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) n) v
  simp only [Cost,wires,fetch,g,ite_eq_left,reads]
  exact ⟨p.trans j,w.total,(Nat.cast_le.mpr w.len).trans j⟩

theorem cost_white (w : Bound r Z₀ n b q) (v : 1 ≤ Z₀) (s : 0 < (Wires.black r.1).1) (m : ℕ)
    (g : shade a.1.1 m ≠ true) : Cost (fetch a r m) (b * Z₀) := by
  have p : (1:ℝ) ≤ b := by exact_mod_cast (s.trans_le w.red)
  have j := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) b) v
  simp only [Cost,wires,fetch,g,ite_eq_right,reads]
  exact ⟨p.trans j,w.small s,(Nat.cast_le.mpr w.red).trans j⟩

end NR15.Tier.OA
