import LDMI.Inherit

/-! Excluding external exchanges in a paid minor (§11.3). The strict
comparison is entirely in the ordered weight type. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {x y i j k h : V} {X G L : Finset V} {A : Mat V K} {d : Dual V W} {c : V → K}
set_option linter.unusedSectionVars false

theorem Dual.Valid.tax_strict (g : d.Valid A L) (pos : k ∈ d.pos)
    (hx : x ∈ X) (sub : X ⊆ d.inside k) (even : X.card % 2 = 0) (out : y ∉ d.inside k) :
    d.tax X < d.tax (insert y (X.erase x)) + d.distance x y := by
  have ny : y ∉ X.erase x := fun h => out (sub (mem_erase.mp h).2)
  have eq (h : V) : (X ∩ d.inside h).card =
      ((X.erase x) ∩ d.inside h).card + if x ∈ d.inside h then 1 else 0 := by
    simpa only [insert_erase hx] using parity_insert (notMem_erase x X) (d.inside h)
  obtain ⟨hk,q⟩ := mem_pos.mp pos
  unfold Dual.tax Dual.distance
  rw [← sum_add_distrib]
  apply sum_lt_sum
  · intro h hh
    rw [eq,parity_insert ny]
    have := g.pos h hh
    by_cases a : x ∈ d.inside h <;> by_cases b : y ∈ d.inside h <;>
      simp [a,b] <;> split_ifs <;> linarith
  · refine ⟨k,hk,?_⟩
    have t := sub hx
    rw [inter_eq_left.mpr sub,even]
    simp only [t,out,if_false,true_iff,zero_ne_one]
    split <;> linarith

theorem Dual.Paid.forbidden (e : d.Paid A X) (g : d.Valid A L) (a : Alt A)
    (pos : k ∈ d.pos) (leg : X ⊆ L) (sub : X ⊆ d.inside k)
    (hx : x ∈ X) (hy : y ∈ L) (out : y ∉ d.inside k)
    (bound : d.distance x y ≤ d.a x - d.a y) :
    ¬Reg A (insert y (X.erase x)) := by
  intro z
  have m := g.reg_bound a (insert_subset hy ((erase_subset ..).trans leg)) z
  have h := g.tax_strict pos hx sub (e.1.even a) out
  have n : y ∉ X.erase x := fun t => out (sub (mem_erase.mp t).2)
  have t : d.value (insert y (X.erase x)) + d.a x = d.a y + d.value X := by
    unfold Dual.value
    rw [sum_insert n,add_assoc,sum_erase_add _ _ hx]
  linarith only [t,m,bound,h,e.2]

/-- Structural side conditions common to both passes of repair. -/
structure Mix (I : Problem V K W) (r : State V K W) (y : V) (c : V → K) : Prop
    extends Raw I r where
  aux : y ∈ I.f.aux r.d.cuts
  fix : c y = 0
  bound : ∀ i ∈ r.live I.f, c i ≠ 0 → r.d.distance i y ≤ r.d.a i - r.d.a y

def State.mix (r : State V K W) (y : V) (c : V → K) : State V K W :=
  { r with A := shear r.A y c }

namespace Mix
variable (m : Mix I r y c)
include m
local notation "s" => r.mix y c

theorem live : y ∈ r.live I.f := mem_union_left _ (mem_union_right _ m.aux)
theorem raw : Raw I s := by
  refine ⟨m.good,m.req,m.choice,m.alt.shear ..,m.lam,?_,⟨m.bal.pair,m.bal.bud⟩,
    m.valid.shear m.live m.bound,m.pos,m.rich⟩
  intro Z sub
  exact (reg_shear_mem m.alt (mem_union_left Z m.aux) m.fix).trans (m.repr _ sub)

theorem internal (hk : k ∈ r.d.cuts) (sg : G ⊆ r.d.reals I.f k)
    (e : r.d.Paid r.A (r.d.internal I.f k G x)) :
    r.d.Paid (s).A (r.d.internal I.f k G x) := by
  refine ⟨?_,e.2⟩
  by_cases hi : y ∈ r.d.inside k
  · exact e.1.shear_mem m.alt (Dual.internal_aux m.aux hi) m.fix
  apply e.1.shear m.alt m.fix
  intro i p n
  have sub := Dual.internal_sub (x := x) sg
  have leg := sub.trans (m.body hk)
  exact e.forbidden m.valid m.alt (Dual.mem_pos.mpr ⟨hk,m.pos k hk⟩)
    leg sub p m.live hi (m.bound _ (leg p) n)

theorem sprigs (w : Sprigs I r) : Sprigs I s := by
  intro k hk i hi
  obtain ⟨x,hx,G,sg,pg,t,h⟩ := w _ hk _ hi
  exact ⟨_,hx,_,sg,pg,t,m.internal hk sg h⟩
end Mix

end LDMI
