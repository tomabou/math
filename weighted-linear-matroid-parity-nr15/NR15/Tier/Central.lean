import NR15.Tier.Stars

/-! Common plus two exterior entries. A repeated common address is
charged to its last slot. The identification is done once per list. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Trim
open NR53 Finset
variable {F I : Type} [Field F] {n : ℕ} {X : Grid F} {a b : Mem ℕ}
  {z : I → ℕ} {c : Ids}

def lastSlot (c : Ids) :=
  NR53.scan (fun _ => 0) (fun j v => store v (c.2 j) (j+1)) c.1

theorem lastSlot_hit (c : Ids) (k : ℕ) (m : Center c k) :
    ∃ j : Fin c.1, c.2 j.val = k ∧ lastSlot c k = j.val+1 := by
  rcases c with ⟨r,c⟩
  induction r with
  | zero => obtain ⟨j,h,_⟩ := m; exact False.elim (Nat.not_lt_zero _ h)
  | succ r ih =>
    change ∃ j : Fin (r+1), c j.val = k ∧
      store (lastSlot (r,c)) (c r) (r+1) k = j.val+1
    by_cases t : c r = k
    · exact ⟨Fin.last _,t,by simp [t]⟩
    obtain ⟨j,h,e⟩ := m
    change j < r+1 at h
    obtain ⟨l,q,u⟩ := ih ⟨j,lt_of_le_of_ne (Nat.le_of_lt_succ h)
      (by rintro rfl; exact t e),e⟩
    exact ⟨l.castSucc,q,by rw [store_other _ _ (Ne.symm t)]; exact u⟩

def piece (G X : Grid F) (r j k : ℕ) :=
  if k = 0 then 0 else G r k * X j k

def centerLeft (G : Grid F) (c : Ids) :=
  fun r t => if lastSlot c (c.2 t) = t+1 then G r (c.2 t) else 0

def centerRight (X : Grid F) (c J : Ids) := fun t j => X (J.2 j) (c.2 t)

namespace Shape
variable [Fintype I] (h : Shape n X a b z c) (G : Grid F)
include h
open scoped Classical

theorem common_sum (r j : ℕ) :
    ∑ t : Fin c.1, centerLeft G c r t.val * X j (c.2 t.val) =
    ∑ k, if Center c (z k) then G r (z k)*X j (z k) else 0 := by
  let f := fun (t : Fin c.1) (k : I) =>
    if z k = c.2 t.val ∧ lastSlot c (z k) = t.val+1 then G r (z k)*X j (z k) else 0
  trans ∑ t : Fin c.1, ∑ k, f t k
  · refine sum_congr rfl fun t _ => ?_
    obtain ⟨u,v⟩ := h.center t
    rw [sum_eq_single u]
    · by_cases g : lastSlot c (c.2 t.val) = t.val+1 <;> simp [centerLeft,f,v,g]
    · intro l _ ne
      simp [f,show z l ≠ c.2 t.val from fun q => ne (h.inj (q.trans v.symm))]
    · simp
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases e : Center c (z k)
  · obtain ⟨t,v,p⟩ := lastSlot_hit _ _ e
    rw [sum_eq_single t]
    · simp [f,v,p,e]
    · intro u _ ne
      simp [f,p,show t.val ≠ u.val from fun a => ne (Fin.ext a.symm)]
    · simp
  · have v (t : Fin c.1) : z k ≠ c.2 t.val := fun q => e ⟨_,t.isLt,q.symm⟩
    simp [f,e,v]

theorem outer_sum (r j t : ℕ) (u : t ≠ 0 → ∃ k, z k = t) :
    piece G X r j t = ∑ k, if z k = t then G r (z k)*X j (z k) else 0 := by
  by_cases e : t = 0
  · simp [piece,e,h.positive]
  obtain ⟨i,v⟩ := u e
  rw [sum_eq_single i]
  · simp [piece,v,e]
  · intro l _ ne
    simp [show z l ≠ t from fun q => ne (h.inj (q.trans v.symm))]
  · simp

theorem full_sum (r : ℕ) (j : Fin n) :
    (∑ t : Fin c.1, centerLeft G c r t.val * X j.val (c.2 t.val)) +
      piece G X r j.val (a j.val) + piece G X r j.val (b j.val) =
    ∑ k, G r (z k)*X j.val (z k) := by
  rw [h.common_sum,h.outer_sum G _ _ _ (fun t => (h.arm j t).1),
    h.outer_sum G _ _ _ (fun t => (h.stem j t).1),← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases q : X j.val (z k) = 0
  · simp [q]
  have av (u : z k = a j.val) : ¬ Center c (z k) ∧ z k ≠ b j.val := by
    have p := h.positive k
    rw [u] at p ⊢
    exact ⟨(h.arm j p).2,h.distinct j j p⟩
  have bv (u : z k = b j.val) : ¬ Center c (z k) := by
    have p := h.positive k
    rw [u] at p ⊢
    exact (h.stem j p).2
  rcases h.supp j k q with e | e | e
  · simp [e,show z k ≠ a j.val from fun g => (av g).1 e,
      show z k ≠ b j.val from fun g => bv g e]
  · rw [ite_eq_right (av e).1,ite_eq_left e,ite_eq_right (av e).2,zero_add,add_zero]
  · rw [ite_eq_right (bv e),ite_eq_right (show z k ≠ a j.val from fun g => (av g).2 e),ite_eq_left e,
      zero_add,zero_add]

end Shape
end NR15.Tier.Trim
