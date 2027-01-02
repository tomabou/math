import NR53.InitLabPeriodRange
import NR53.RepairChildren
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Watch
open NR53 NR53.Repair NR53.Phys Finset Front Wedge Skew Skew.Hubs
open NR53.Branched.Rescan.Period
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α a b : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
variable {V : Type} [Fintype V] {s i j : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
  {h g v : Pile F} {k l r : ℕ}


def bottom (h : Pile F) (k : ℕ) := ∑ t ∈ range k, (h.2.2 t).1

def core (h : Pile F) (k : ℕ) :=
  let c := h.2.2 k
  (c.1,c.2.1,c.2.2.1)

structure Save (h g : Pile F) (k : ℕ) : Prop where
  height : k ≤ g.2.1
  cores : ∀ t < k, core h t = core g t

theorem Save.trans (a : Save h g k) (b : Save g v k) : Save h v k :=
  ⟨b.height, fun _ w => (a.cores _ w).trans (b.cores _ w)⟩

theorem Save.level (a : Save h g k) : bottom h k = bottom g k :=
  sum_congr rfl (fun t e => (Prod.mk.inj  (a.cores t (mem_range.mp e))).1)

structure Rise (h g : Pile F) (a : ℤ) : Prop where
  pos : 0 ≤ a
  cost : (Repair.length g:ℤ) ≤ Repair.length h + a
  save : ∀ k, k ≤ h.2.1 → (bottom h k:ℤ) + a < Repair.length g → Save h g k

theorem Rise.trans (r : Rise h g a) (s : Rise g v b) : Rise h v (a+b) := by
  have := r.cost;have := r.pos;have := s.pos;have := s.cost
  refine ⟨by omega,by omega,?_⟩
  intro k y w
  have c := r.save k y (by omega)
  exact c.trans (s.save k c.height (by rw [← c.level];omega))

theorem Rise.refl (h : Pile F) : Rise h h 0 :=
  ⟨le_rfl,le_of_eq (add_zero _).symm,fun _ y _ => ⟨y,fun _ _ => rfl⟩⟩

theorem Rise.advance (w : Drift l h g) (p : 0 ≤ a)
    (c : (Repair.length g:ℤ) ≤ Repair.length h + a) :
    Rise h g a := by
  refine ⟨p,c,?_⟩
  intro k y e
  refine ⟨?_,fun j q => by unfold core;rw [w.saved y _ q]⟩
  cases w with
  | resize => exact y
  | push => exact le_trans y (Nat.le_succ _)
  | pop t w =>
    by_cases q : k = h.2.1
    · subst k
      have z : Repair.length (Pile.pop h) = bottom h h.2.1 := by
        rw [bottom,← Nat.sub_add_cancel t,sum_range_succ]
        simp only [Repair.length,Pile.pop,Pile.top,Pile.datum,add_comm]
      omega
    exact Nat.le_sub_one_of_lt (lt_of_le_of_ne y q)

end NR15.Watch
