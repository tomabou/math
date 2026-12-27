import ModelLoop

/-!
# Scalar and counting sums

Both sums are loops over the canonical layout. In a scalar sum, each
addition is compiled using the selected backend. The bound on the height
of every suffix justifies the capacity used by that addition.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank
open Carrier

private theorem enum_sum {ι M : Type} [Index ι] [Fintype ι] [AddCommMonoid M]
    (f : ι → M) : ((Index.enum ι).map f).sum = ∑ i, f i := by
  classical
  have e : (Index.enum ι).toFinset = Finset.univ :=
    Finset.ext (fun i => by simp [Index.mem_enum])
  rw [← List.sum_toFinset f (Index.nodup_enum ι),e]

private theorem sumHeight {ι F : Type} [Field F] [Height F] {s : ℕ}
    {f : ι → F} (h : ∀ i, ht (f i) ≤ s) (l : List ι) :
    ht (l.map f).sum ≤ l.length * (s+1) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (ht_add _ _).trans (by have := h i; omega)

theorem Outcome.good_fold {M R ι : Type} [AddCommMonoid M]
    {n b h w scale : ℕ} {r : M → R → Prop} {f : ι → M}
    {start : Outcome R} {body : ι → Outcome R} {join : R × R → Outcome R}
    (pos : 1 ≤ scale) (base : start.Good (r 0) scale h)
    (term : ∀ i, (body i).Good (r (f i)) (b*scale) h)
    (add : ∀ i (l : List ι), l.length < n → ∀ u v, r (f i) u → r (l.map f).sum v →
      (join (u,v)).Good (r (f i + (l.map f).sum)) scale h)
    (l : List ι) (le : l.length ≤ n) :
    (fold start body join w l).Good (r (l.map f).sum)
      ((l.length+1)*(b+w+3)*scale) h := by
  induction l with
  | nil =>
    rw [List.map_nil,List.sum_nil]
    exact base.weaken (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  | cons i l ih =>
    rw [List.length_cons] at le
    have hl := ih (by omega)
    have k := add i l le _ _ (term i).ok hl.ok
    rw [List.map_cons,List.sum_cons,List.length_cons]
    refine ((((term i).follow hl).follow k).pay (w+2)).weaken ?_
    rw [Nat.succ_mul (l.length+1),Nat.add_mul (_*_),Nat.add_mul (b+w),Nat.add_mul b]
    have := Nat.le_mul_of_pos_right w pos
    omega

namespace Cert
variable {F X ι : Type} [Field F] [Height F] [Carrier F X] [Fintype ι] [Index ι]
    {P : X → Prop} {b s : ℕ}

private theorem fold_work {a term join b scale : ℕ} (h : term ≤ b*scale) (hp : a ≤ scale)
    (hj : join ≤ scale) (hs : 1 ≤ scale) (n w s : ℕ) :
    a+term+join+n*(term+join+w+2) ≤ (n+1)*(b+w+s+3)*scale := by
  rw [Nat.mul_assoc,Nat.succ_mul,Nat.add_comm (n*_)]
  have := Nat.le_mul_of_pos_right w hs
  apply Nat.add_le_add
  · simp only [Nat.add_mul]
    omega
  · apply Nat.mul_le_mul_left
    simp only [Nat.add_mul]
    omega

def sumN {f : X → ι → ℕ}
    (h : Cert F (fun p : X × ι => P p.1) (fun p => f p.1 p.2) b) :
    Cert F P (fun x => ∑ i, f x i) ((Fintype.card ι+1)*(b+Index.width ι+3)) where
  lower A := ⟨.fold (.literal 0) (h.lower A).code (.num .plus),
      fun e => ⟨trivial,(h.lower A).noField e,trivial⟩,
      .fold (.literal 0) (h.lower A).safe (.num .plus),
      by
        rw [Code.work,Index.length_enum]
        exact fold_work (h.lower A).work_le A.positive A.positive A.positive _ _ 0,by
    intro hc x hx u hu
    have le : b ≤ A.cap := le_trans (by rw [Nat.succ_mul]; omega) hc
    rw [Code.run,← Index.length_enum ι,← enum_sum (f x)]
    refine Outcome.good_fold (r := Eq) (n := (Index.enum ι).length)
      (f := f x) A.positive ⟨rfl,A.positive,Nat.zero_le _⟩ ?_ ?_ _ le_rfl
    · exact fun i => (h.lower A).spec le (x,i) hx (u,i)
        ⟨hu,(Carrier.index_iff A.repr i i).mpr rfl⟩
    · intro i l _ v w ev ew
      exact ⟨congrArg₂ Nat.add ev ew,A.positive,Nat.zero_le _⟩⟩

def sum {f : X → ι → F}
    (h : Cert F (fun p : X × ι => P p.1) (fun p => f p.1 p.2) b)
    (hf : ∀ x, P x → ∀ i, ht (f x i) ≤ s) :
    Cert F P (fun x => ∑ i, f x i) ((Fintype.card ι+1)*(b+Index.width ι+s+3)) where
  lower A := ⟨.fold A.zero (h.lower A).code (A.binary .add),
      fun e => ⟨e.zero,(h.lower A).noField e,e.binary .add⟩,
      .fold A.zero_safe (h.lower A).safe (A.binary_safe .add),
      by
        rw [Code.work,Index.length_enum]
        exact fold_work (h.lower A).work_le A.zero_work (A.binary_work .add) A.positive _ _ s,by
    intro hc x hx u hu
    have le : b ≤ A.cap := le_trans (by rw [Nat.succ_mul]; omega) hc
    have hs : s ≤ A.cap := le_trans (by rw [Nat.succ_mul]; omega) hc
    have hl : Fintype.card ι * (s+1) ≤ A.cap :=
      (Nat.mul_le_mul (Nat.le_succ _) (by omega)).trans hc
    rw [Code.run,← enum_sum (f x)]
    have e := Index.length_enum ι
    refine Outcome.Good.weaken (Outcome.good_fold (r := A.repr) (n := Fintype.card ι)
      (f := f x) (b := b) A.positive A.zero_ok ?_ ?_ _ e.le) ?_
    · exact fun i => (h.lower A).spec le (x,i) hx (u,i)
        ⟨hu,(Carrier.index_iff A.repr i i).mpr rfl⟩
    · intro i l lt v w ev ew
      refine A.binary_ok .add ev ew ((hf x hx i).trans hs) ?_ ?_
      · exact (sumHeight (hf x hx) l).trans ((Nat.mul_le_mul_right _ lt.le).trans hl)
      · have k := sumHeight (hf x hx) (i :: l)
        rw [List.map_cons,List.sum_cons,List.length_cons] at k
        exact k.trans ((Nat.mul_le_mul_right _ lt).trans hl)
    · change ((Index.enum ι).length+1)*(b+Index.width ι+3)*A.scale ≤ _
      rw [e]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))⟩

end Cert
end BoundedRank
