import NR53.RootQuery

/-! The price of a real support is the sum of the two endpoint
prices of each of its names. This lemma uses no independence of the
chosen columns and no distinctness assumption between their hubs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ}
  {B Z : Form F (I → F)} {c z : I → F}
  {w b u d : ℤ} {x y : Ext F (I → F)}

def pairPrice (R : Hubs D H) (p : I → ℤ) (i : U) :=
  p (R.tip i) + p (R.hub (R.tag i))

theorem bundle_price (R : Hubs D H) (p s : I → ℤ) (Q : Finset U) :
    Exposure p s (∑ i ∈ Q, pairPrice R p i) (∑ i ∈ Q, pairPrice R s i)
      (bundle R Q.toList) (bundle R Q.toList) := by
  classical
  have a (l : List U) (h : l.Nodup) :
      Exposure p s (∑ i ∈ l.toFinset, pairPrice R p i) (∑ i ∈ l.toFinset, pairPrice R s i)
        (bundle R l) (bundle R l) := by
    induction l with
    | nil => simp only [List.toFinset_nil,sum_empty,bundle]; exact .nil
    | cons i l ih =>
      obtain ⟨n,v⟩ := List.nodup_cons.mp h
      have m : i ∉ l.toFinset := by simpa
      rw [List.toFinset_cons,sum_insert m,sum_insert m,bundle]
      exact ((Exposure.atom p s _).product (Exposure.atom p s _)).product (ih v)
  simpa only [Finset.toList_toFinset] using a Q.toList Q.nodup_toList

theorem read_bundle (R : Hubs D H) (z : I → F) (Q : Finset U) :
    tested (matrixForm D.form) D.c z (bundle R Q.toList) ≠ 0 ↔ R.success z Q :=
  bundle_test R D.c z Q.nodup_toList (fun _ => mem_toList)

variable {D' : Family F I U} {R' : Hubs D' H} {g : I → Prop}

structure Filtered (R : Hubs D H) (R' : Hubs D' H) (p s : I → ℤ) : Prop where
  contacts : Compatible p s (matrixForm D.form) (matrixForm D'.form)
  inputs : D'.c = D.c
  tip : R'.tip = R.tip
  hub : ∀ i, R'.hub (R'.tag i) = R.hub (R.tag i)

namespace Filtered
variable (a : Filtered R R' p s)
include a

end Filtered
end NR53.Wedge
