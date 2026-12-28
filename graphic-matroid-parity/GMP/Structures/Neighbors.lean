import GMP.Structures.Bucket

/-!
# Reporting the neighbors of a changed element

Insertion returns the two endpoints of the replaced gap.
Deletion returns the two endpoints of the resulting gap.
-/

namespace GMP.Structures.Rings

open GMP.Cost

def push (s : Pair × Data) : Run (Pair × Data) :=
  Cost.bind (read s.2.1 s.1.1 0) fun b =>
    frame splice ((s.1.1,b),s)

def pop (s : ℕ × Data) : Run (Pair × Data) :=
  Cost.bind (read s.2.2 s.1 0) fun a =>
  Cost.bind (read s.2.1 s.1 0) fun b =>
    frame splice ((a,b),(a,s.1),s.2)

section
variable {F : Type} [Field F] [DecidableEq F]
theorem push_checked : Checked F push := by certify_cost [splice_checked (F := F)]
theorem pop_checked : Checked F pop := by certify_cost [splice_checked (F := F)]
end

theorem push_cost (s : Pair × Data) : (push s).2 = 13 := rfl
theorem pop_cost (s : ℕ × Data) : (pop s).2 = 15 := rfl

variable {σ : Equiv.Perm ℕ} {u x z : ℕ} {xs l r : List ℕ}

theorem Chain.head (c : Chain σ u xs z) : σ u = xs.head?.getD z := by
  cases xs with
  | nil => exact c
  | cons _ _ => exact c.1

theorem Chain.neighbors (c : Chain σ u (l++x::r) z) :
    (σ.symm x,σ x) = (l.getLast?.getD u,r.head?.getD z) := by
  induction l generalizing u with
  | nil =>
    simp only [List.nil_append,Chain] at c
    have e : σ.symm x = u := by rw [← c.1,Equiv.symm_apply_apply]
    exact Prod.ext e c.2.head
  | cons a l ih =>
    rw [List.cons_append] at c
    have h := ih c.2
    rw [List.getLast?_cons]
    exact h

variable {R : Type} {M B : ℕ} {slot key : R → ℕ}
  {s l₁ r₁ : List R} {y : R} {A : Data}

structure Stored (M B : ℕ) (slot key : R → ℕ) (s : List R) (A : Data) : Prop where
  linked : ∃ σ, Valid A (M+B) σ ∧ Layout M B slot key s σ

theorem start_stored (M B : ℕ) (slot key : R → ℕ) :
    Stored M B slot key [] (start (M+B)).1 :=
  ⟨_,start_valid _,empty_layout _ _ _ _⟩

def gap (M : ℕ) (slot key : R → ℕ) (l r : List R) (k : ℕ) :=
  ((group slot key l k).getLast?.getD (M+k),(group slot key r k).head?.getD (M+k))

theorem Stored.push_spec (s0 : Stored M B slot key s A) (y : R) (small : slot y < M)
    (has : key y < B) (absent : slot y ∉ s.map slot) :
    let t := push ((M+key y,slot y),A)
    t.1.1 = gap M slot key [] s (key y) ∧ Stored M B slot key (y::s) t.1.2 := by
  obtain ⟨σ,v,h⟩ := s0.linked
  exact ⟨Prod.ext rfl ((v.left.2 (M+key y) (by omega)).trans (h.bucket _ has).head),
    ⟨_,splice_valid v (by omega) (by omega),h.fresh y small has absent⟩⟩

theorem Stored.pop_spec (s0 : Stored M B slot key (l₁++y::r₁) A) :
    let t := pop (slot y,A)
    t.1.1 = gap M slot key l₁ r₁ (key y) ∧ Stored M B slot key (l₁++r₁) t.1.2 := by
  obtain ⟨σ,v,h⟩ := s0.linked
  have fy := h.good y (by simp)
  have small : slot y < M+B := by omega
  have circ := h.bucket _ fy.2
  rw [group_append,group_cons,ite_eq_left rfl] at circ
  exact ⟨(Prod.ext (v.right.2 _ small) (v.left.2 _ small)).trans circ.neighbors,
    ⟨_,detach_valid v small,h.remove⟩⟩

end GMP.Structures.Rings
