import NR15.Root.RelayBest
import NR15.DP.Residual

/-! Read-out after a pivot through a replicated output. Eliminating a
used relay leaves no outgoing entries at any of its siblings. An unused
relay keeps its unit incidence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Relay
open DP Finset
variable {F : Type} [Field F] {P Q R V D : Finset ℕ} {A : Columns F} {a b c x y : Col F}
  {i j h k : ℕ}

def projection (V D : Finset ℕ) (h k : ℕ) (A : Columns F) (a b : Col F)
    (Q : Finset ℕ) (i : ℕ) :=
  Project (insert h V) (move D h k A) (carry D h k a) (carry D h k b) Q i

namespace Wired
variable (u : Wired R V D h k A a b)
include u

theorem used (s : P ⊆ R) (w : Touch P D j) (l : i ∈ R) (n : i ∉ D)
    (v : projection V D h k A a b (insert h P) i y) :
    ∃ x, Project V A a b P i x ∧
      (∀ c : Col F, Copy D k c → act (insert h P) i y (carry D h k c) = act P i x c) := by
  let x := Function.update y j (y h)
  have t : Transport P h j x y := by
    refine ⟨by simp [x],?_,fun i _ ne => (Function.update_of_ne ne _ _).symm⟩
    have z := v.transit h (by simp)
    rwa [move,ite_eq_left rfl,w.read_wire u.toBlock s,wire,ite_eq_right n] at z
  have eq (c : Col F) : carry D h k c i = c i := by simp [carry,u.ne l,n]
  have cut (c : Col F) (f : Copy D k c)
      (z : DP.read (insert h P) y (carry D h k c) = carry D h k c i) :
      DP.read P x c = c i := (w.read_carry u.toBlock s t f).symm.trans (z.trans (eq c))
  refine ⟨x,⟨?_,cut _ u.top v.first,cut _ u.bottom v.second⟩,?_⟩
  · intro r hr
    obtain ⟨rp,rv⟩ := mem_inter.mp hr
    have z := v.transit r (mem_inter.mpr ⟨mem_insert_of_mem rp,mem_insert_of_mem rv⟩)
    rw [move,ite_eq_right (u.ne (s rp))] at z
    exact cut _ (u.same r rv) z
  intro c f
  rw [act,eq,w.read_carry u.toBlock s t f]
  rfl

theorem sibling (s : P ⊆ R) (w : Pair V A a b P) (t : Touch P D j)
    (l : i ∈ D) (v : projection V D h k A a b (insert h P) i y)
    (c : Col F) (e : c i = c j) : act (insert h P) i y c = 0 := by
  have test := (u.single s t).mpr w
  have pj : j ∈ insert h P := mem_insert_of_mem t.used
  have eq (d : Col F) : carry D h k d i = carry D h k d j := by
    simp [carry,u.ne (u.live l),u.ne (s t.used),l,t.member]
  have p : projection V D h k A a b (insert h P) i (Pi.single j 1) := by
    refine ⟨?_,(read_single pj _).trans (eq _).symm,(read_single pj _).trans (eq _).symm⟩
    intro r hr
    rw [read_single pj]
    by_cases rh : r = h
    · simp [move,rh,wire,l,t.member]
    rw [move,ite_eq_right rh,eq]
  rw [Project.act_eq test v p,act,read_single pj,e,sub_self]

theorem no_touch (s : P ⊆ R) (d : ¬(P ∩ D).Nonempty) (n : i ∉ D)
    (v : projection V D h k A a b P i y) :
    Project V A a b P (if i = h then k else i) y ∧
      (∀ c : Col F, act P i y (carry D h k c) = act P (if i = h then k else i) y c) := by
  have eq (c : Col F) : carry D h k c i = c (if i = h then k else i) := by
    by_cases l : i = h <;> simp [carry,l,n]
  have same (c : Col F) : DP.read P y (carry D h k c) = DP.read P y c := by
    apply read_congr (fun _ _ => rfl)
    intro l hl
    have z : l ∉ D := fun r => d ⟨l,mem_inter.mpr ⟨hl,r⟩⟩
    simp [carry,u.ne (s hl),z]
  refine ⟨⟨?_,(same _).symm.trans (v.first.trans (eq _)),
    (same _).symm.trans (v.second.trans (eq _))⟩,?_⟩
  · intro r hr
    obtain ⟨rp,rv⟩ := mem_inter.mp hr
    have z := v.transit r (mem_inter.mpr ⟨rp,mem_insert_of_mem rv⟩)
    rw [move,ite_eq_right (u.ne (s rp))] at z
    exact (same _).symm.trans (z.trans (eq _))
  intro c
  rw [act,eq,same]
  rfl

theorem dormant (s : P ⊆ R) (w : Pair V A a b P) (d : ¬(P ∩ D).Nonempty) (l : i ∈ D)
    (v : projection V D h k A a b P i y) : Vanish P y := by
  have eq (c : Col F) : carry D h k c i = 0 := by simp [carry,u.ne (u.live l),l]
  apply Project.zeros v ((u.unused s d).mpr w) _ (eq a) (eq b)
  intro r hr
  rw [move,ite_eq_right (u.ne (s (mem_inter.mp hr).1)),eq]

omit u in
theorem unit (d : ¬(P ∩ D).Nonempty) (i : ℕ) (y : Col F) :
    act P i y (wire D) = wire D i := by
  have z : Vanish P (wire D : Col F) := fun l hl =>
    ite_eq_right fun r => d ⟨l,mem_inter.mpr ⟨hl,r⟩⟩
  rw [act,z.right,sub_zero]

end Wired
end NR15.Root.Relay
