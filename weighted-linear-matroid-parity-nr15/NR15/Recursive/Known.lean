import NR15.Digit.Scale

/-!
Cost scaling for a parity-basis problem with a supplied feasible basis.
For this internal use we must not shift every weight by the same constant.
Odd responses can have different cardinalities. A virtual initial frame
of charge -1, with all singleton prices -4, permits a signed top bit.
All subsequent frames are the original signed truncations.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Recursive
open NR53 NR53.Phase Finset
variable {F : Type} [Field F] [DecidableEq F] {r p : ℕ}

structure Known (F : Type) [Field F] where
  data : Input F
  basis : Mem Bool
  pos : 0 < data.rows
  complete : CompletePairs data.matrix (data.decode basis)

def flatTree : TreeData := (0,fun _ => -4,fun _ _ => false,fun _ => 0)

theorem flat {A : Mat F r p} {J : Selection p} (h : CompletePairs A J) :
    Stamp (h:=0) A (fun _ => -4) J A (readTree r flatTree) ∧
    Compact (h:=0) A (fun _ => -4) J A (readTree r flatTree) := by
  have a : Stamp (h:=0) A (fun _ => -4) J A (readTree r flatTree) := by
    refine ⟨h,trivial_extension _,⟨fun i => Fin.elim0 i,?_⟩,?_,by omega⟩
    · intro i x z _
      simp [Extra.pay_zero,readTree,flatTree,Prices.edge]
    · have w := h.2
      simp [Weak.lower,readTree,flatTree,cost,Prices.total]
      omega
  have n : Neat (r:=r) (h:=0) (p:=p) A :=
    ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  refine ⟨a,⟨a.basis,a.extension,n,a.weak,a.attained,fun i => Fin.elim0 i,?_⟩,
    fun i => Fin.elim0 i,?_⟩
  · intro x _ y _
    simp [readTree,flatTree,Prices.edge]
    exact ⟨4,by norm_num⟩
  · ext x i
    change Fin (r+0+0) at i
    induction i using Fin.addCases with
    | left i => simp [Prices.face,Neat.required,Fin.addCases]
    | right i => exact Fin.elim0 i

namespace Known
variable (z : Known F)

def input := (z.data,z.basis)
def initial : Carry F := (z.basis,noneChosen,(0,z.data.2.1),flatTree)

abbrev scaledInput : Input F :=
  (z.data.1,z.data.2.1,tab 0 z.data.pairs (fun i => ((z.data.rows:ℤ)+1)*z.data.2.2 i))

def length := digits z.data.rows (high z.data) + 1

def table : Phase.Bundle F :=
  ((z.scaledInput,z.length),truncated z.data.pairs z.scaledInput.2.2 z.length)

abbrev atFrame (k : ℕ) : Input F :=
  (z.data.1,z.data.2.1,if k = 0 then fun _ => -1 else z.table.2 (z.length-k))

theorem positions : 0 < z.data.pairs := by
  have := z.complete.2
  have := card_le_univ (z.data.decode z.basis)
  rw [Fintype.card_fin] at this
  have := z.pos
  omega

theorem scale_eq : z.scaledInput.weight = scaled z.data.rows z.data.weight := by
  funext j
  change tab 0 z.data.pairs (fun i => ((z.data.rows:ℤ)+1)*z.data.2.2 i) j.val = _
  exact tab_in _ _ (show j.val < z.data.pairs from j.isLt)

theorem next_frame (j : ℕ) : z.atFrame (j+1) = view z.table (j+1) := by
  unfold atFrame; rw [ite_eq_right (Nat.succ_ne_zero j)]; rfl

theorem trunc (k : ℕ) (p : 0 < k) :
    (z.atFrame k).weight = prefixCost (scaled z.data.rows z.data.weight) (z.length-k) := by
  rw [← z.scale_eq]
  funext i
  unfold atFrame Input.weight
  rw [ite_eq_right p.ne']
  exact truncated_input z.scaledInput _ (Nat.sub_le z.length k) i

theorem finish : (z.atFrame z.length).weight = scaled z.data.rows z.data.weight := by
  rw [z.trunc z.length (Nat.succ_pos _),Nat.sub_self,prefix_zero]

theorem signed (i : Fin z.data.pairs) :
    -1 ≤ (z.atFrame 1).weight i ∧ (z.atFrame 1).weight i ≤ 0 := by
  have h := bounded_high z.data i
  have h1 : (z.data.weight i) ≤ 2*(high z.data:ℤ) := by omega
  have h2 : -(z.data.weight i) ≤ 2*(high z.data:ℤ) := by omega
  have hi : ((z.data.rows:ℤ)+1)*(2*(high z.data:ℤ)) <
      2^digits z.data.rows (high z.data) := by exact_mod_cast digits_cover _ _
  rw [z.trunc 1 (by decide)]
  simp only [prefixCost,length,Nat.add_sub_cancel,scaled]
  have s : 0 ≤ (z.data.rows:ℤ)+1 := by omega
  have a := Int.mul_le_mul_of_nonneg_left h1 s
  have b := Int.mul_le_mul_of_nonneg_left h2 s
  constructor
  · apply (Int.le_ediv_iff_mul_le (by positivity)).mpr
    linarith
  · exact Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul (by positivity)).mpr (by linarith))

theorem charge_start : currentCost (z.atFrame 0) z.initial = fun _ => -4 := by
  have e : (z.atFrame 0).decode z.initial.2.1 = ∅ := by
    ext j
    simp [Input.decode,initial,noneChosen]
  unfold currentCost
  rw [e]
  funext j
  simp [markedCost,workCost,mark,atFrame,Input.weight]

theorem at_start :
    Invariant (z.atFrame 0) z.initial ∧ Recorded (z.atFrame 0) z.initial := by
  have u := z.charge_start
  unfold currentCost at u
  obtain ⟨s,c⟩ := flat z.complete
  unfold Invariant Recorded currentCost
  rw [u]
  exact ⟨s,c,card_eq_zero.mpr (eq_empty_of_forall_notMem fun i => Fin.elim0 i)⟩

theorem gap (k : ℕ) (h : k < z.length) (a : Carry F)
    (start : k = 0 → a = z.initial) (i : Fin z.data.pairs) :
    2*currentCost (z.atFrame k) a i ≤ 4*(z.atFrame (k+1)).weight i ∧
    4*(z.atFrame (k+1)).weight i ≤ 2*currentCost (z.atFrame k) a i+12 := by
  by_cases t : k = 0
  · subst k
    rw [start rfl,z.charge_start]
    change 2*(-4:ℤ) ≤ 4*(z.atFrame 1).weight i ∧ 4*(z.atFrame 1).weight i ≤ 2*(-4:ℤ)+12
    have v := z.signed i
    omega
  have eq : z.length-k = z.length-(k+1)+1 := by omega
  unfold currentCost markedCost
  rw [z.trunc _ (Nat.pos_of_ne_zero t),z.trunc _ (Nat.succ_pos _),eq]
  have u := digit_bounds (scaled z.data.rows z.data.weight) (z.length-(k+1))
    (fun j : Fin (z.atFrame k).pairs => decide (j ∈ (z.atFrame k).decode a.2.1)) i
  exact ⟨sub_nonneg.mp u.1,(sub_le_iff_le_add.mp u.2).trans_eq (add_comm _ _)⟩

end Known
end NR15.Recursive
