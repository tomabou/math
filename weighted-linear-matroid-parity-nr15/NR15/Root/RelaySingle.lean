import NR15.Root.RelayOrder

/-! The numerical comparison with one selected occurrence of a repeated
row. Expansion of the unit column preserves all the other columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Relay
open DP Finset
variable {F : Type} [Field F] {P Q R V D : Finset ℕ} {A : Columns F} {a b x y : Col F}
  {i j h k : ℕ}

structure Wired (R V D : Finset ℕ) (h k : ℕ) (A : Columns F) (a b : Col F) : Prop
    extends Block R V D h k where
  same : ∀ j ∈ V, Copy D k (A j)
  top : Copy D k a
  bottom : Copy D k b

def Transport (P : Finset ℕ) (h j : ℕ) (x y : Col F) :=
  y h = x j ∧ y j = 0 ∧ ∀ i ∈ P, i ≠ j → y i = x i

def accepts (V D : Finset ℕ) (h k : ℕ) (A : Columns F) (a b : Col F) :=
  Pair (insert h V) (move D h k A) (carry D h k a) (carry D h k b)

structure Touch (P D : Finset ℕ) (j : ℕ) : Prop where
  used : j ∈ P
  member : j ∈ D
  unique : ∀ i ∈ P, i ∈ D → i = j

theorem Touch.read_wire (w : Touch P D j) (u : Block R V D h k) (s : P ⊆ R) (y : Col F) :
    DP.read (insert h P) y (wire D) = y j := by
  have n : h ∉ P := fun z => u.fresh (s z)
  have fresh : h ∉ D := fun z => u.fresh (u.live z)
  rw [read_insert n,show (wire D : ℕ → F) h = 0 from ite_eq_right fresh,mul_zero,zero_add]
  rw [DP.read,sum_eq_single_of_mem _ w.used,wire,ite_eq_left w.member,mul_one]
  intro i hi ne
  rw [wire,ite_eq_right (fun m => ne (w.unique i hi m)),mul_zero]

theorem Touch.read_carry (w : Touch P D j) (u : Block R V D h k) (s : P ⊆ R)
    (e : Transport P h j x y) (v : Copy D k a) :
    DP.read (insert h P) y (carry D h k a) = DP.read P x a := by
  have n : h ∉ P := fun z => u.fresh (s z)
  rw [read_insert n,e.1,show carry D h k a h = a k by simp [carry],← v _ w.member]
  rw [DP.read,DP.read,← add_sum_erase _ _ w.used,← add_sum_erase P (fun i => x i*a i) w.used,
    e.2.1,zero_mul,zero_add]
  apply congrArg (x j*a j + ·)
  apply sum_congr rfl
  intro i hi
  obtain ⟨ne,ip⟩ := mem_erase.mp hi
  rw [e.2.2 _ ip ne,carry,ite_eq_right (u.ne (s ip)),
    ite_eq_right (fun m => ne (w.unique i ip m))]

namespace Wired
variable (u : Wired R V D h k A a b)
include u

theorem single (s : P ⊆ R) (w : Touch P D j) :
    accepts V D h k A a b (insert h P) ↔ Pair V A a b P := by
  have n : h ∉ P := fun z => u.fresh (s z)
  have eq : insert h P \ insert h V = P \ V := by
    ext i
    by_cases h : i = h <;> simp [h,n]
  have jh := u.ne (s w.used)
  constructor
  · intro l
    refine ⟨eq ▸ l.two,?_⟩
    intro x kill top bot
    let y := Function.update (Function.update x j 0) h (x j)
    have t : Transport P h j x y := by
      refine ⟨Function.update_self ..,by simp [y,jh],?_⟩
      intro i hi ne
      simp [y,u.ne (s hi),ne]
    have v : Vanish (insert h P) y := by
      apply l.inject y _
        ((w.read_carry u.toBlock s t u.top).trans top)
        ((w.read_carry u.toBlock s t u.bottom).trans bot)
      intro i hi
      obtain ⟨i₀,i₁⟩ := mem_inter.mp hi
      by_cases a : i = h
      · rw [move,ite_eq_left a,w.read_wire u.toBlock s]
        exact t.2.1
      have i₂ := (mem_insert.mp i₁).resolve_left a
      rw [move,ite_eq_right a,w.read_carry u.toBlock s t (u.same i i₂)]
      exact kill _ (mem_inter.mpr ⟨(mem_insert.mp i₀).resolve_left a,i₂⟩)
    intro i hi
    by_cases a : i = j
    · rw [a,← t.1,v _ (mem_insert_self _ _)]
    exact (t.2.2 i hi a).symm.trans (v _ (mem_insert_of_mem hi))
  intro l
  refine ⟨eq.symm ▸ l.two,?_⟩
  intro y kill top bot
  let x := Function.update y j (y h)
  have t : Transport P h j x y := by
    refine ⟨by simp [x],?_,?_⟩
    · have e := kill h (by simp)
      rwa [move,ite_eq_left rfl,w.read_wire u.toBlock s] at e
    exact fun i _ ne => (Function.update_of_ne ne _ _).symm
  have v : Vanish P x := by
    apply l.inject x _
      ((w.read_carry u.toBlock s t u.top).symm.trans top)
      ((w.read_carry u.toBlock s t u.bottom).symm.trans bot)
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    have e := kill i (mem_inter.mpr ⟨mem_insert_of_mem a,mem_insert_of_mem b⟩)
    rwa [move,ite_eq_right (u.ne (s a)),w.read_carry u.toBlock s t (u.same _ b)] at e
  intro i hi
  rcases mem_insert.mp hi with rfl|m
  · exact t.1.trans (v _ w.used)
  by_cases a : i = j
  · exact a.symm ▸ t.2.1
  exact (t.2.2 i m a).trans (v i m)

end Wired
end NR15.Root.Relay
