import NR15.Tier.WiWalk
import NR53.InitLabPeriodPointer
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

variable {p q s₀ : ℕ}

/-- A frame is numbered by its depth, starting at one. -/
def roof (h : Pile F) (k : ℕ) :=
  if k = h.2.1 then Repair.length h else bottom h (k+1)

structure Tick (h : Pile F) (k : ℕ) (t : ℤ) : Prop where
  base : 0 < k
  range : k ≤ h.2.1
  lo : (bottom h k : ℤ) ≤ t
  hi : t < (roof h k : ℤ)

structure Retained (h g : Pile F) (p q : ℕ) (a : ℤ)  : Prop extends Rise h g a where
  tick : ∀ k t, Tick h k t → t + a < Repair.length g →
    Tick g k t ∧ savedName h p k = savedName g q k

theorem Retained.trans (r : Retained h g p q a) (s : Retained g v q s₀ b) :
    Retained h v p s₀ (a+b) := by
  refine ⟨r.toRise.trans s.toRise,?_⟩
  intro k t y e
  have := s.cost;have := r.pos
  obtain ⟨w,u⟩ := r.tick k t y (by omega)
  obtain ⟨d,l⟩ := s.tick k t w (by omega)
  exact ⟨d,u.trans l⟩

theorem Retained.refl (h : Pile F) (p : ℕ) : Retained h h p p 0 :=
  ⟨Rise.refl h,fun _ _ e _ => ⟨e,rfl⟩⟩

theorem next_eq (w : Drift l h g) (e : k ≤ h.2.1) (f : k < g.2.1) :
    roof h k = bottom g (k+1) := by
  by_cases r : k = h.2.1
  · subst k
    cases w with
    | resize => exact absurd f (lt_irrefl _)
    | pop t _ =>
      change h.2.1 < h.2.1 - 1 at f
      omega
    | push i v x a =>
      rw [roof,ite_eq_left rfl,bottom,sum_range_succ]
      change h.1 + (∑ t ∈ range h.2.1, (h.2.2 t).1) =
        (∑ t ∈ range h.2.1, ((Pile.add h l i v x a).2.2 t).1) +
          ((Pile.add h l i v x a).2.2 h.2.1).1
      rw [add_comm]
      congr 1
      · apply sum_congr rfl
        intro j b
        simp [Pile.add,store_other _ _ (mem_range.mp b).ne]
      simp [Pile.add,store]
  rw [roof,ite_eq_right r]
  exact Save.level (h:=h) (g:=g) (k:=k+1)
    ⟨f,fun j d => by unfold core; rw [w.saved (show k+1 ≤ h.2.1 by omega) _ d]⟩

theorem Retained.advance (w : Drift l h g) (m : 0 ≤ a)
    (c : (Repair.length g:ℤ) ≤ Repair.length h + a)
    (e : ∀ k, k ≤ h.2.1 → k ≤ g.2.1 → savedName h p k = savedName g q k) :
    Retained h g p q a := by
  have r := Rise.advance w m c
  refine ⟨r,?_⟩
  intro k t y b
  have u := y.lo
  have d := r.save k y.range (by omega)
  refine ⟨⟨y.base,d.height,by rwa [← d.level],?_⟩,e _ y.range d.height⟩
  rw [roof]
  split
  · omega
  next a =>
    rw [← next_eq w y.range (lt_of_le_of_ne d.height a)]
    exact y.hi

end NR15.Watch
