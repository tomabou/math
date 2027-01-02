import NR53.WindowLayout
import NR53.WindowLists

/-! W.7 for a single support. End windows may be partial and there is no lower bound on the number of occupied positions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows
open Finset Nested
variable {n m k b p i j r l s h t w : ℕ} {f g : Mem ℕ}
  {A B C : Finset ℕ} {u v : Mem Bool} {R : Mem (Mem Bool)}

section
variable {a z : Order}

def slots (n : ℕ) (a : Order) (u : Mem Bool) := (group n u).image a.1

def bands (h : ℕ) (A : Finset ℕ) := A.image (fun i => i/h)

theorem Lined.solid (d : Valid n a) (q : Lined n a u)
    (e : i ∈ slots n a u) (f : j ∈ slots n a u) :
    Icc i j ⊆ slots n a u := by
  obtain ⟨x,g,rfl⟩ := mem_image.mp e
  obtain ⟨y,w,rfl⟩ := mem_image.mp f
  obtain ⟨b,c⟩ := mem_group.mp g
  obtain ⟨v,z⟩ := mem_group.mp w
  intro p m
  obtain ⟨s,t⟩ := mem_Icc.mp m
  have l := t.trans_lt (d.place _ v)
  have a₀ := d.axis _ l
  have a₁ := d.forth _ l
  exact mem_image.mpr ⟨a.2 p,mem_group.mpr ⟨a₀,q x b y v _ a₀ c z
    (by rwa [a₁]) (by rwa [a₁])⟩,a₁⟩

theorem bands_span (p : 0 < h) (v : i ≤ j) :
    h * #(Icc (i/h) (j/h)) ≤ 2*h + #(Icc i j) := by
  have a : i/h ≤ j/h := Nat.div_le_div_right v
  have b := Nat.mul_div_le j h
  have z := Nat.mod_add_div i h
  have l := Nat.mod_lt i p
  rw [Nat.card_Icc,Nat.card_Icc,Nat.mul_sub,Nat.mul_add,mul_one]
  omega

theorem Lined.count (d : Valid n a) (q : Lined n a u) (p : 0 < h) :
    h * #(bands h (slots n a u)) ≤ 2*h + #(group n u) := by
  let V := slots n a u
  by_cases e : V.Nonempty
  · have b := min'_mem V e
    have c := max'_mem V e
    have z : bands h V ⊆ Icc (V.min' e/h) (V.max' e/h) := by
      intro i g
      obtain ⟨y,w,rfl⟩ := mem_image.mp g
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (min'_le V _ w),
        Nat.div_le_div_right (le_max' V _ w)⟩
    have v : #V ≤ #(group n u) := card_image_le
    exact (Nat.mul_le_mul_left _ (card_le_card z)).trans
      ((bands_span p (min'_le V _ c)).trans
        (Nat.add_le_add_left ((card_le_card (q.solid d b c)).trans v) _))
  · change h * #(bands h V) ≤ _
    rw [not_nonempty_iff_eq_empty.mp e]
    simp [bands]

/-! Every nonempty window detected by the bounded query is one of the bands charged to the contiguous support. Padding can never create a charge. -/
theorem hits (d : Valid n a) (p : 0 < h) (v : meets n h a u l = true) :
    l ∈ bands h (slots n a u) := by
  obtain ⟨j,q,z,e⟩ := meets_iff.mp v
  have b : h*l+j ∈ slots n a u := mem_image.mpr
    ⟨_,mem_group.mpr ⟨d.axis _ z,e⟩,d.forth _ z⟩
  exact mem_image.mpr ⟨_,b,by simp [Nat.mul_add_div,p,Nat.div_eq_of_lt q]⟩

theorem hits_le (d : Valid n a) (r : Lined n a u) (p : 0 < h) (t : ℕ) :
    h * #(group t (meets n h a u)) ≤ 2*h + #(group n u) := by
  have e : group t (meets n h a u) ⊆ bands h (slots n a u) := by
    intro i b
    exact hits d p (mem_group.mp b).2
  exact (Nat.mul_le_mul_left _ (card_le_card e)).trans (r.count d p)

end

/-! W.7 for the actual active lists. The multiplier w is the maximum number of updates whose support contains a given axis. No assumption of independent or distinct supports is required. -/
def Sparse (n k w : ℕ) (R : Mem (Mem Bool)) :=
  ∀ j < n, #(group k (fun i => R i j)) ≤ w

theorem switch (n k : ℕ) (R : Mem (Mem Bool)) :
    (∑ i ∈ range k, #(group n (R i))) =
    ∑ j ∈ range n, #(group k (fun i => R i j)) := by
  have c (n : ℕ) (v : Mem Bool) : #(group n v) = ∑ i ∈ range n, if v i then 1 else 0 := by simp [group]
  simp only [c]
  rw [sum_comm]

theorem Sparse.total (q : Sparse n k w R) :
    (∑ i ∈ range k, #(group n (R i))) ≤ n*w := by
  rw [switch]
  exact (sum_le_sum (fun j a => q j (mem_range.mp a))).trans (by simp)

theorem NestedRows.w7 (e : NestedRows n k R) (q : Sparse n k w R)
    (p : 0 < h) (t : ℕ) :
    h * (∑ l ∈ range t, (active n h k (layout n k R) R l).1) ≤
      2*k*h + n*w := by
  let a := layout n k R
  let S : Mem (Mem Bool) := fun i => meets n h a (R i)
  have b : (∑ l ∈ range t, (active n h k a R l).1) =
      ∑ i ∈ range k, #(group t (S i)) := by
    rw [switch]
    exact sum_congr rfl (fun l _ => list_card (active_list ..))
  rw [b,mul_sum]
  refine (sum_le_sum (fun i r => hits_le (layout_ok n k R) (e.lined (mem_range.mp r)) p t)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
  exact add_le_add (by apply le_of_eq;ring) q.total

end NR53.Windows
