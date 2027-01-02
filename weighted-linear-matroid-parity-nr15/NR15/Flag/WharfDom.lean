import NR15.Flag.WharfDistinct
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Wharf
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}

variable {I L : Type} [DecidableEq I] [DecidableEq L] 
    {n k t i j : ℕ} {d : I → Ledger F n L} {v : I → ℕ} {b : I}
    {u : Form F} {l m : I}

variable {A : TagTree.Array} {tag : L → ℕ} {o : ℕ} {α : I → ℕ}
    (w : Spec u d v b k)
    (tags : ∀ l, Bundle.Resides (d l) (Bottom.prior u.1 (v l)) tag A o (α l))

include tags in
theorem get_arm (i : Fin (d l).n) :
    Bundle.name (packet u (v l)) i.val = addr u d v ⟨l,some i⟩ :=
  tab_in _ _ (i.isLt.trans_eq (tags l).len.symm)

include w tags in
theorem Spec.stores (a : o ≤ beginAt u.2) (l : I) :
    Bundle.Resides (d l) (packet u (v l)) tag A (beginAt u.2) (α l) := by
  have y := tags l
  refine ⟨⟨y.len,?_,y.color,y.price⟩,?_,?_⟩
  · intro i p j q t
    have f (i : ℕ) (h : i ∈ Finset.range (Bundle.count (packet u (v l)))) : i < (d l).n :=
      (mem_range.mp h).trans_eq y.len
    rw [get_arm (u:=u) (l:=l) tags ⟨i,f _ p⟩,get_arm (u:=u) (l:=l) tags ⟨j,f _ q⟩] at t
    exact (w.apart (l:=l) (m:=l) ⟨i,f _ p⟩ ⟨j,f _ q⟩ t).2
  · intro i
    rw [get_arm (u:=u) (l:=l) tags]
    exact w.limits _
  intro i
  exact (y.trace i).grow (fun _ _ => rfl) a le_rfl

end NR15.Flag.Aux.Wharf
