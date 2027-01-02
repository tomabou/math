import NR15.Flag.WharfDom
import NR15.Flag.AuxMarks
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Wharf
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {I I' L L' : Type} [DecidableEq I] [DecidableEq I'] [DecidableEq L] [DecidableEq L']
    {n m k k' : ℕ} {d : I → Ledger F n L} {v : I → ℕ} {b : I}
    {d' : I' → Ledger F m L'} {v' : I' → ℕ} {l : I}
    {u u' : Form F} {i i' : ℕ} {f : I ≃ I'}

/-- Equality before renaming raw arms by the actual wire address. -/
structure PriorMatch (u u' : Form F) (i i' : ℕ) : Prop where
  count : sizeOfCard u'.1 i' = sizeOfCard u.1 i
  data : (prior u'.1 i').2 = (prior u.1 i).2
  arm : live u' i' = live u i

variable (a : PriorMatch u u' i i')

include a
theorem PriorMatch.packet (e : Wharf.arm u' i' = Wharf.arm u i) :
    Wharf.packet u' i' = Wharf.packet u i := by
  rw [Wharf.packet,Wharf.packet,a.count,a.data,e]

theorem PriorMatch.off (h : i ≠ center u.2) (h' : i' ≠ center u'.2) :
    Wharf.packet u' i' = Wharf.packet u i := by
  apply a.packet
  funext j
  simp only [Wharf.arm,h,h',false_and,ite_false,a.arm]

theorem PriorMatch.dup (h : i = center u.2) (h' : i' = center u'.2)
    (e : last u.2 = 0) (e' : last u'.2 = 0)
    (k : N u'.2 = N u.2) (b : base u'.2 = base u.2) :
    Wharf.packet u' i' = Wharf.packet u i := by
  apply a.packet
  funext j
  simp only [Wharf.arm,h,h',e,e',and_self,ite_true,copy,k,b]

omit a
variable (s : Spec u d v b k) (s' : Spec u' d' v' (f b) k')
    (sides : ∀ j, j ≠ b → PriorMatch u u' (v j) (v' (f j)))
    (pre : last u'.2 = last u.2) (stamp : base u'.2 = base u.2)
    (raw : ∀ j, Epoch.raw u'.2.1 (v' (f j)) = Epoch.raw u.2.1 (v j))
include s s'
theorem Spec.center_iff (j : I) : v' (f j) = center u'.2 ↔ v j = center u.2 := by
  rw [s'.chosen,s.chosen,s'.injective.eq_iff,f.injective.eq_iff,s.injective.eq_iff]

include pre stamp raw in
theorem Spec.hub_map (j : I) : hub u'.2 (v' (f j)) = hub u.2 (v j) := by
  simp only [hub,s.center_iff s' j,stamp,pre,raw]

include sides in
theorem Spec.packets
    (eq : packet u' (v' (f b)) = packet u (v b)) (j : I) :
    packet u' (v' (f j)) = packet u (v j) := by
  by_cases t : j = b
  · subst j;exact eq
  have m : v j ≠ center u.2 := by rw [s.chosen];exact s.injective.ne t
  exact (sides j t).off m (mt (s.center_iff s' j).mp m)

end NR15.Flag.Aux.Wharf
