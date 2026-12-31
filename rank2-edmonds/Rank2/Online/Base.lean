import Rank2.Online.Tab

/-! Executable primitive index ranges. -/
set_option autoImplicit false
namespace Rank2.Online.Listing

def finUp (n : ℕ) : (d : ℕ) → d ≤ n → Run (List (Fin n))
  | 0, _ => .step [] 8
  | d+1, h =>
    let t := finUp n d (by omega)
    ⟨⟨n-(d+1),by omega⟩::t.val,16+t.work,t.peak⟩

theorem finUp_ok (n d : ℕ) (h : d ≤ n) :
    let r := finUp n d h
    r.val.length = d ∧ (∀ i, i ∈ r.val ↔ n ≤ i.val+d) ∧ Sorted r.val ∧
      r.work ≤ 16*d+8 ∧ r.peak = 0 := by
  induction d with
  | zero =>
    simp only [finUp,Run.step,List.length_nil,true_and,List.not_mem_nil,Sorted,
      and_true]
    exact ⟨fun i => iff_of_false id (Nat.not_le_of_gt i.isLt),.nil,le_rfl⟩
  | succ d ih =>
    obtain ⟨hl,hm,hs,hw,hp⟩ := ih (by omega)
    simp only [finUp,List.length_cons,hl,List.mem_cons,hm,Sorted,List.pairwise_cons,hp]
    refine ⟨trivial,fun i => ?_,⟨fun i hi => ?_,hs⟩,by omega,trivial⟩
    · simp only [Fin.ext_iff]
      omega
    · change n-(d+1) < i.val
      omega

theorem base_fee (n : ℕ) : 16*n+8 ≤ listCost 1 n := by
  have h : 16 ≤ 512 * limit n := by unfold limit;omega
  have ht := Nat.mul_le_mul_right (n+1) h
  rw [listCost,Nat.one_mul]
  exact (show 16*n+8 ≤ 16*(n+1) by omega).trans ht

instance fin (n : ℕ) : Listing (Fin n) where
  fee := 1
  empty := decide (n=0)
  make _ := finUp n n le_rfl
  test := by
    rw [decide_eq_true_iff,← List.length_eq_zero_iff,(finUp_ok n n le_rfl).1]
  sorted := (finUp_ok n n le_rfl).2.2.1
  all := fun i => ((finUp_ok n n le_rfl).2.1 i).mpr (by omega)
  work := by
    rw [(finUp_ok n n le_rfl).1]
    exact (finUp_ok n n le_rfl).2.2.2.1.trans (base_fee n)
  peak := (finUp_ok n n le_rfl).2.2.2.2

instance : Listing Bool where
  fee := 1
  empty := false
  make _ := .step [false,true] 8
  test := by simp [Run.step]
  sorted := by
    change Sorted [false,true]
    simp only [Sorted,List.pairwise_cons]
    exact ⟨fun i hi => by simp at hi;subst i;decide,fun _ h => by contradiction,.nil⟩
  all := by intro i;cases i <;> simp [Run.step]
  work := (show 8 ≤ 16*2+8 by decide).trans (base_fee 2)
  peak := rfl

instance : Listing Unit where
  fee := 1
  empty := false
  make _ := .step [()] 8
  test := by simp [Run.step]
  sorted := by simp [Sorted,Run.step]
  all := by intro i;cases i;simp [Run.step]
  work := (show 8 ≤ 16*1+8 by decide).trans (base_fee 1)
  peak := rfl

end Rank2.Online.Listing
