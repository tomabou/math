import Rank2.Extension.Wire

/-! Composing simulations. Work is bounded for every coordinate surviving
the entire run, including conditionals whose selected branch can be cheaper. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {c : ℕ} {k : Kit I}
  {A B C : Wire}

namespace Sim
variable {p : Code A B} {q : Machine I A B}

theorem seq {p' : Code B C} {q' : Machine I B C}
    (hp : Sim s c p q) (hp' : Sim s c p' q') :
    Sim s c (p.seq p') (q.seq q') := by
  intro E x u hE hx
  let r := exec q (E,x)
  let t := fun i => exec p (u i)
  have h := hp E x u hE hx
  have d := hp' r.val.1 r.val.2 (fun i => (t i).val) h.1 (fun i hi => (h.2 i hi).2.1)
  refine ⟨d.1,fun i hi => ?_⟩
  obtain ⟨hl,hr,hw⟩ := d.2 i hi
  have h' := h.2 i hl
  refine ⟨h'.1,hr,?_⟩
  rw [exec,Code.run,bind_work,exec,Code.run,bind_work,Nat.mul_add]
  exact Nat.add_le_add h'.2.2 hw

theorem keep {p' : Code (Both A B) C} {q' : Machine I (Both A B) C}
    (hp : Sim s c p q) (hp' : Sim s c p' q') :
    Sim s c (p.keep p') (Machine.keep (A := A) (B := B) (C := C) q q') := by
  intro E x u hE hx
  let r := exec q (E,x)
  let t := fun i => exec p (u i)
  have h := hp E x u hE hx
  have d := hp' r.val.1 (x,r.val.2) (fun i => (u i,(t i).val)) h.1
    (fun i hi => ⟨hx i (h.2 i hi).1,(h.2 i hi).2.1⟩)
  refine ⟨d.1,fun i hi => ?_⟩
  obtain ⟨hl,hr,hw⟩ := d.2 i hi
  have h' := h.2 i hl
  refine ⟨h'.1,hr,?_⟩
  simp only [exec,Machine.keep,Code.run,bind_work,bind_val,Run.pure,zero_add,Nat.mul_add]
  exact Nat.add_le_add h'.2.2 hw

theorem pair {p' : Code A C} {q' : Machine I A C}
    (hp : Sim s c p q) (hp' : Sim s c p' q') :
    Sim s c (p.pair p') (Machine.pair (A := A) (B := B) (C := C) q q') := by
  intro E x u hE hx
  let r := exec q (E,x)
  have h := hp E x u hE hx
  have d := hp' r.val.1 x u h.1 (fun i hi => hx i (h.2 i hi).1)
  refine ⟨d.1,fun i hi => ?_⟩
  obtain ⟨hl,hr,hw⟩ := d.2 i hi
  have h' := h.2 i hl
  refine ⟨h'.1,⟨h'.2.1,hr⟩,?_⟩
  simp only [exec,Machine.pair,Machine.keep,Code.run,bind_work,bind_val,Run.pure,
    zero_add,add_zero,Nat.mul_add]
  exact Nat.add_le_add h'.2.2 hw

theorem passive (hc : 1 ≤ c) {q : Code (encode I A) (encode I B)}
    (ho : ∀ i (x : (encode I A) K) (v : A L), Rel s i A x v →
      Rel s i B (exec q x).val (exec p v).val ∧ (exec q x).work ≤ (exec p v).work) :
    Sim s c p (Machine.passive I (A := A) (B := B) q) := by
  intro E x u hE hx
  refine ⟨hE,fun i hi => ?_⟩
  have h := ho i x (u i) (hx i hi)
  refine ⟨hi,h.1,?_⟩
  simp only [exec,Machine.passive,Code.run, bind_work,Run.pure,zero_add,add_zero]
  exact h.2.trans (Nat.le_mul_of_pos_left _ hc)

theorem conseq {p' : Code A B} (hp : Sim s c p q)
    (e : ∀ x : A L, exec p x = exec p' x) : Sim s c p' q := by
  intro E x u hE hx
  have h := hp E x u hE hx
  refine ⟨h.1,fun i hi => ?_⟩
  rw [← e]
  exact h.2 i hi

end Sim
end Rank2.Extension
