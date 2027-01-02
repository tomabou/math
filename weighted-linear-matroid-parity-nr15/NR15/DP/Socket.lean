import NR15.DP.WakePivot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


variable {r m : ℕ → ℕ} {B Y : Columns F} {k : ℕ} {χ φ' : ℕ → Bool}

/-- Simultaneous replacement of copies by columns supported on their
class's pivot. The scalar on that pivot need not be normalised. -/
structure Switch (R V : Finset ℕ) (A B : Columns F) (m : ℕ → ℕ) (P E : Finset ℕ) : Prop where
  sep : Disjoint P E
  same : ∀ i ∈ V, i ∉ E → ∀ j ∈ R, B i j = A i j
  change : ∀ i ∈ V, i ∈ E → ∃ k ∈ P ∩ V, k < i ∧ m k = m i ∧
    (∀ j ∈ R, A k j = A i j) ∧ ∀ j ∈ R, j ≠ k → B i j = 0

namespace Switch
theorem refl (R V : Finset ℕ) (A : Columns F) (m P) : Switch R V A A m P ∅ :=
  ⟨disjoint_empty_right _,fun _ _ _ _ _ => rfl,fun _ _ x => False.elim (notMem_empty _ x)⟩

variable (v : Switch R V A B m P E)
include v

theorem project (pr : P ⊆ R) (h : i ∈ R) :
    Project V B a b P i x ↔ Project V A a b P i x := by
  have eq (j) (l : j ∈ P ∩ V) (k) (y : k ∈ R) :=
    v.same j (mem_inter.mp l).2 (disjoint_left.mp v.sep (mem_inter.mp l).1) k y
  have r (j) (l : j ∈ P ∩ V) : read P x (B j) = read P x (A j) :=
    read_congr (fun _ _ => rfl) (fun k hk => eq _ l _ (pr hk))
  constructor
  · exact fun e => ⟨fun j l => (r j l).symm.trans ((e.transit j l).trans (eq j l i h)),e.first,e.second⟩
  exact fun e => ⟨fun j l => (r j l).trans ((e.transit j l).trans (eq j l i h).symm),e.first,e.second⟩

theorem wake (pr : P ⊆ R) (w : Reach R V B a b P i) : Wake m R V A a b P i := by
  induction w with
  | source h k s => exact .source h k s
  | @next i j x h l n u p z ih =>
    have g := (v.project pr h.row.1).mp p
    by_cases e : j ∈ E
    · obtain ⟨k,tk,lt,km,c,y⟩ := v.change j u e
      obtain ⟨kp,kv⟩ := mem_inter.mp tk
      refine .copy ih l n u g kp kv lt km c ?_
      intro t
      apply z
      have o : read P x (B j) = 0 := by
        refine sum_eq_zero fun a ha => ?_
        by_cases s : a = k
        · rw [s,t,zero_mul]
        rw [y a (pr ha) s,mul_zero]
      rw [act,o,y i h.row.1 (fun f => h.row.2 (f ▸ kp)),sub_self]
    have t := v.same j u e
    have r : read P x (B j) = read P x (A j) :=
      read_congr (fun _ _ => rfl) fun _ ha => t _ (pr ha)
    refine .next ih l n u g ?_
    rwa [act,r,t _ h.row.1] at z

theorem cells (p : Coarsens V m r) (h : Cuts R V A r) : Cuts R V B r := by
  intro i hi
  obtain ⟨C,w⟩ := h _ hi
  let f := fun i => if i ∈ E then 0 else C.weight i
  refine ⟨⟨C.part,C.out,f,C.sub,C.rows,?_⟩,w⟩
  intro k hk j hj n
  have kv := C.sub hk
  by_cases e : k ∈ E
  · obtain ⟨l,t,_,s,_,y⟩ := v.change k kv e
    have ne : j ≠ l := by
      rintro rfl
      apply n
      rw [w] at hk ⊢
      have jv := (mem_inter.mp t).2
      exact mem_cell.mpr ⟨jv,(p _ jv _ kv s).trans (mem_cell.mp hk).2⟩
    rw [y j hj ne,show f k = 0 from ite_eq_left e,zero_mul]
  rw [v.same k kv e j hj,show f k = _ from ite_eq_right e]
  exact C.rank _ hk _ hj n
end Switch


end NR15.DP
