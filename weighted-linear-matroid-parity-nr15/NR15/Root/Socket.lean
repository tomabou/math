import NR15.Root.RelaySingle
import NR15.DP.Cut

/-! Raising an arm in a transit star. The changed columns see a
single unit on the selected row before the Schur update. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Relay
open DP Finset
variable {F : Type} [Field F] {P Q R V E : Finset ℕ} {A : Columns F} {a b x y : Col F}
  {i j h k : ℕ}

structure Lead (R V E : Finset ℕ) (j : ℕ) (A : Columns F) : Prop where
  live : E ⊆ R
  transit : E ⊆ V
  pivot : j ∈ R
  used : j ∈ V
  order : ∀ k ∈ E, j < k
  same : ∀ k ∈ E, ∀ i ∈ R, A k i = A j i

def raise (E : Finset ℕ) (j : ℕ) (A : Columns F) : Columns F :=
  fun k => if k ∈ E then Pi.single j (-1) else A k

theorem right_single (p : j ∈ P) (x : Col F) : DP.read P x (Pi.single j (-1)) = -x j := by
  rw [DP.read,sum_eq_single_of_mem _ p,Pi.single_eq_same,mul_neg,mul_one]
  exact fun i _ n => by rw [Pi.single_eq_of_ne n,mul_zero]

theorem clip (s : j ∈ Q) (z : y j = 0) :
    DP.read Q y x = DP.read (Q.erase j) y x := by
  rw [← insert_erase s,read_insert (notMem_erase _ _),z,zero_mul,zero_add,
    erase_insert (notMem_erase _ _)]

namespace Lead
variable (u : Lead R V E j A)
include u

theorem earlier : j ∉ E := fun e => lt_irrefl _ (u.order _ e)

theorem triangle (g : Triangle R V A) : Triangle R V (raise E j A) := by
  intro k hk i hi l
  unfold raise
  split
  · rename_i e
    exact Pi.single_eq_of_ne (lt_of_lt_of_le (u.order k e) l).ne' _
  exact g _ hk _ hi l

theorem alive (g : Alive R V A) : Alive R V (raise E j A) := by
  intro k hk
  unfold raise
  split
  · exact ⟨j,u.pivot,by simp⟩
  exact g k hk

theorem no_touch (s : P ⊆ R) (w : Pair V A a b P) (pj : j ∈ P) (k) (pk : k ∈ P) :
    k ∉ E := by
  intro e
  exact (u.order k e).ne (distinct_col w (mem_inter.mpr ⟨pj,u.used⟩)
    (mem_inter.mpr ⟨pk,u.transit e⟩) (fun i hi => (u.same _ e _ (s hi)).symm))

theorem touch (w : Pair V (raise E j A) a b Q) (m : k ∈ Q) (e : k ∈ E) :
    j ∈ Q ∧ Touch Q E k := by
  refine ⟨?_,m,e,?_⟩
  · obtain ⟨i,hi,h⟩ := present w (mem_inter.mpr ⟨m,u.transit e⟩)
    by_cases z : i = j
    · exact z ▸ hi
    simp [raise,e,Pi.single_eq_of_ne z] at h
  intro i hi d
  exact distinct_col w (mem_inter.mpr ⟨hi,u.transit d⟩)
    (mem_inter.mpr ⟨m,u.transit e⟩)
    (fun _ _ => by simp [raise,d,e])

theorem untouched (s : P ⊆ R) (d : ∀ i ∈ P, i ∉ E) :
    Pair V (raise E j A) a b P ↔ Pair V A a b P := by
  have eq (i) (hi : i ∈ P ∩ V) : raise E j A i = A i := ite_eq_right (d _ (mem_inter.mp hi).1)
  exact ⟨change s (fun _ _ => Iff.rfl) (fun i hi p _ => congrFun (eq i hi) p)
      (fun _ _ => rfl) (fun _ _ => rfl),
    change s (fun _ _ => Iff.rfl) (fun i hi p _ => congrFun (eq i hi).symm p)
      (fun _ _ => rfl) (fun _ _ => rfl)⟩

theorem reduce (s : Q ⊆ R) (m : j ∈ Q) (t : Touch Q E k) :
    Pair V (raise E j A) a b Q ↔ Pair V A a b (Q.erase j) := by
  have eq : Q.erase j \ V = Q \ V := by
    ext i
    rw [mem_sdiff,mem_erase,mem_sdiff]
    have : i ∉ V → i ≠ j := fun ni e => ni (e ▸ u.used)
    tauto
  have rep : k ∈ Q.erase j ∩ V := mem_inter.mpr ⟨mem_erase.mpr
    ⟨(u.order _ t.member).ne',t.used⟩,u.transit t.member⟩
  have same (y : Col F) :
      DP.read (Q.erase j) y (A k) = DP.read (Q.erase j) y (A j) :=
    read_congr (fun _ _ => rfl) (fun i hi => u.same k t.member i (s (mem_erase.mp hi).2))
  constructor
  · intro w
    refine ⟨eq.symm ▸ w.two,?_⟩
    intro x kill top bot
    let y := Function.update x j 0
    have z : y j = 0 := by simp [y]
    have move (c : Col F) : DP.read Q y c = DP.read (Q.erase j) x c :=
      (clip m z).trans (read_congr (fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _)
        (fun _ _ => rfl))
    have v : Vanish Q y := by
      apply w.inject _ _ ((move a).trans top) ((move b).trans bot)
      intro i hi
      unfold raise
      split
      · rw [right_single m,z,neg_zero]
      rw [move]
      by_cases a : i = j
      · rw [a,← same]
        exact kill _ rep
      exact kill i (mem_inter.mpr ⟨mem_erase.mpr ⟨a,(mem_inter.mp hi).1⟩,(mem_inter.mp hi).2⟩)
    intro i hi
    have e := v i (mem_erase.mp hi).2
    rwa [show y i = x i from Function.update_of_ne (mem_erase.mp hi).1 _ _] at e
  intro w
  refine ⟨eq ▸ w.two,?_⟩
  intro y kill top bot
  have z : y j = 0 := by
    have h := kill k (mem_inter.mpr ⟨t.used,u.transit t.member⟩)
    rwa [raise,ite_eq_left t.member,right_single m,neg_eq_zero] at h
  have v : Vanish (Q.erase j) y := by
    apply w.inject y _ ((clip m z).symm.trans top) ((clip m z).symm.trans bot)
    intro i hi
    obtain ⟨pi,vi⟩ := mem_inter.mp hi
    have qi := (mem_erase.mp pi).2
    by_cases e : i ∈ E
    · rw [t.unique _ qi e,same,← clip m z]
      have h := kill _ (mem_inter.mpr ⟨m,u.used⟩)
      rwa [raise,ite_eq_right u.earlier] at h
    have h := kill _ (mem_inter.mpr ⟨qi,vi⟩)
    rwa [raise,ite_eq_right e,clip m z] at h
  intro i hi
  by_cases d : i = j
  · exact d.symm ▸ z
  exact v _ (mem_erase.mpr ⟨d,hi⟩)

end Lead
end NR15.Root.Relay
