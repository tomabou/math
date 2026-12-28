import GMP.Direct.Stamp

/-! # Erasure changes one timestamp and leaves the guard invariant -/

namespace GMP.Direct

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack

namespace Stamp
open GMP.Near.Fixed
open GMP.Shell (Meta)

variable {N : ℕ} {a₀ : Array Meta} {u v : Front (Fin N)} {i l : Fin N}
  {guard : Fin N → Bool} {epoch : ℕ}
variable {x : Store}

theorem Fits.read (ok : Fits u x) (i j : Fin N) :
    value ((erase (x,i.val)).1,j.val) = if j = i then x.1+2 else value (x,j.val) := by
  simp only [value,erase,Cost.bind,Cost.add,Reduction.ArrayCode.keep,Cost.write,
    Array.getElem?_setIfInBounds,ok.size,ite_eq_left i.isLt]
  by_cases eq : i = j
  · subst j
    simp
  simp only [Ne.symm eq,ite_false,Fin.val_inj,eq]

theorem Fits.erase (ok : Fits u x) (i : Fin N) :
    Fits (u.erase i) (Stamp.erase (x,i.val)).1 := by
  refine ⟨?_,?_,?_⟩
  · exact Array.size_setIfInBounds.trans ok.size
  · intro j
    rw [ok.read]
    simp only [Front.erase]
    split
    · simp
    exact ok.active j
  intro j
  rw [ok.read]
  change _ ≤ x.1+2
  split
  · exact le_rfl
  exact ok.upper j

theorem Same.erase (law : Same guard x) (ok : Fits u x) (live : u.keep i = true) :
    Same guard (Stamp.erase (x,i.val)).1 := by
  intro j
  change (decide (value ((Stamp.erase (x,i.val)).1,j.val) = 0) ||
    decide (value ((Stamp.erase (x,i.val)).1,j.val) = x.1+2)) = _
  rw [ok.read]
  by_cases eq : j = i
  · subst j
    simp [ok.kept law live]
  rw [ite_eq_right eq]
  exact law j

end Stamp
end GMP.Direct
