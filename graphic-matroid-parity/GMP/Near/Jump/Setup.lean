import GMP.Near.Jump.Code

/-!
# Correctness and scalar cost of the ancestor table

Even an empty or entirely inactive instance uses the same loop.
No depth-dependent search is performed during a query.
-/

namespace GMP.Near.Jump

open GMP.Cluster GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Sample GMP.Near.Virtual

def Done (s : Store) (a : Tape) (z : Journal) (D i : ℕ) (t : Array ℕ) :=
  t.size = cells D a.size ∧ ∀ {k d v}, k ≤ 36 → d ≤ D → Live a v →
    address D a.size k d v < i → CorrectAt s a z D t k d v

variable {s : Store} {a : Tape} {z : Journal} {R N K H D U k d u v w i j : ℕ} {t : Array ℕ}

theorem Done.extend (h : Done s a z D (address D a.size k d v) t)
    (links : Linked s a R N K H z) (base : 2 ≤ D) (hk : k ≤ 36) (hd : d ≤ D) (hv : v < a.size) :
    let i := address D a.size k d v
    Done s a z D (i+1) (t.setIfInBounds i (advance t z D a.size k d v)) := by
  have lt := (address_lt hk hd hv).trans_eq h.1.symm
  refine ⟨Array.size_setIfInBounds.trans h.1,?_⟩
  intro p e w scale index live before
  rcases (Nat.le_of_lt_succ before).eq_or_lt with same|old
  · obtain ⟨l,m,r⟩ := decode (k := p) index live.bound
    rw [same] at l m r
    obtain ⟨x,y,t'⟩ := decode (k := k) hd hv
    obtain rfl := x.symm.trans l
    obtain rfl := y.symm.trans m
    obtain rfl := t'.symm.trans r
    unfold CorrectAt up get
    rw [load_write _ _ _ _ lt,ite_eq_left rfl]
    apply advance_spec links base hd live
    intro j x b hx hb l
    have bound : j ≤ 36 := by
      by_contra! bad
      have wrong := scale_lt (D := D) (U := a.size) (hk.trans_lt bad) hd hv x b
      exact l.not_ge wrong.le
    exact h.2 bound hx hb l
  unfold CorrectAt up get
  rw [load_write _ _ _ _ lt,ite_eq_right old.ne.symm]
  exact h.2 scale index live old

theorem Done.step (h : Done s a z D i t) (links : Linked s a R N K H z)
    (base : 2 ≤ D) (lt : i < cells D a.size) :
    Done s a z D (i+1) (Jump.step i ((D,a.size),z) t).1 ∧
      (Jump.step i ((D,a.size),z) t).2 ≤ 268 := by
  obtain ⟨k,d,v,eq⟩ := unpack (x := 37) (y := D+1) (z := a.size) lt
  have applyStep (k d v) (hk : k ≤ 36) (hd : d ≤ D) (hv : v < a.size)
      (atKey : i = address D a.size k d v) :
      Done s a z D (i+1) (Jump.step i ((D,a.size),z) t).1 ∧
        (Jump.step i ((D,a.size),z) t).2 ≤ 268 := by
    subst i
    obtain ⟨val,cost⟩ := step_spec D a.size t z hk hd hv
    rw [val]
    exact ⟨h.extend links base hk hd hv,cost⟩
  exact applyStep _ _ _ (Nat.le_of_lt_succ k) (Nat.le_of_lt_succ d) v eq.symm

theorem setup_spec (links : Linked s a R N K H z) (base : 2 ≤ D) :
    let x := setup ((D,a.size),z)
    Directory s a z D x.1 ∧ x.2 ≤ 9+273*cells D a.size := by
  have init : Done s a z D 0 (Array.replicate (cells D a.size) 0) :=
    ⟨Array.size_replicate,fun _ _ _ lt => (Nat.not_lt_zero _ lt).elim⟩
  obtain ⟨h,cost⟩ := loop_bound (Done s a z D) init
    (fun _ hi _ old => old.step links base hi)
  simp only [setup,Cost.bind,capacity_eq,alloc]
  exact ⟨⟨base,fun hk hd hv => h.2 hk hd hv (address_lt hk hd hv.bound)⟩,by omega⟩

end GMP.Near.Jump
