import GMP.Direct.Guard

/-! # Charging the first stamp of every row -/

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

def initial (z : Array Meta × ℕ) :=
  if (Meta.readAt z.1 z.2).kind = 0 then 1 else 0

def initialCode : Formula Bit initial := by fixed_formula
def countCode : Formula Bit (fun x : Array Meta => x.size) := by fixed_formula

def start (a : Array Meta) : Run (Array Meta × Store) :=
  let v := table countCode initialCode 0 a
  ((a,0,v.1),v.2)

theorem checked : Checked Bit start := by
  have post : Move Bit (fun v : Array Meta × Array ℕ => (v.1,0,v.2)) := by certify_cost
  have raw := Checked.output (checkedTable countCode initialCode 0) post
  exact raw

noncomputable def rate := (table_spec countCode initialCode 0).choose

theorem seeded (fit : Seed.Fits a₀ u) :
    let v := start a₀
    v.1.1 = a₀ ∧ Fits u v.1.2 ∧ Same u.keep v.1.2 ∧ v.2 ≤ rate*(N+1) := by
  let t := table countCode initialCode 0 a₀
  have cell : Near.Fixed.Exact a₀.size (fun i => initial (a₀,i)) t.1 :=
    ((table_spec countCode initialCode 0).choose_spec a₀).1
  have key (i : Fin N) : value ((0,t.1),i.val) = if u.keep i then 0 else 1 := by
    have e : decide ((Meta.readAt a₀ i.val).kind ≠ 0) = u.keep i := congrArg Prod.fst (fit.row i)
    simp only [value,cell.cell _ (i.isLt.trans_eq fit.size.symm),Option.getD_some,← e,
      initial,decide_eq_true_eq]
    split <;> simp_all
  refine ⟨rfl,⟨cell.size.trans fit.size,?_,?_⟩,?_,?_⟩
  · intro i
    change value ((0,t.1),i.val) = 0 ↔ _
    rw [key]
    cases u.keep i <;> decide
  · intro i
    change value ((0,t.1),i.val) ≤ 2
    rw [key]
    split <;> decide
  · intro i
    change seen ((0,t.1),i.val) = u.keep i
    simp only [seen,key]
    cases u.keep i <;> decide
  have fee := ((table_spec countCode initialCode 0).choose_spec a₀).2
  rw [fit.size] at fee
  exact fee

theorem setup (h : FrozenChart G s t k a) :
    let v := start h.pack.1.1
    v.1.1 = h.pack.1.1 ∧ Fits (h.atStart true) v.1.2 ∧
      Same (h.atStart true).keep v.1.2 ∧ v.2 ≤ rate*(numRows n m+1) := by
  apply seeded
  rw [FrozenChart.atStart,h.empty_front]
  exact h.seed_fits

end Stamp
end GMP.Direct
