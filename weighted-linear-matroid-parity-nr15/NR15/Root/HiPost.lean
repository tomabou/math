import NR15.Root.HiAlone
import NR15.Canopy.Log

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

open NR15.Ridge
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
variable {r d : ℕ}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {u v : Slip F (Fin n)} {xs ys zs : List (Slip F (Fin n))}

local notation "Tag" => orderTag n f

variable {X : Tableau F}

theorem Shadow.no_tiny (h : Shadow n f g d) (t : Thick n f) (z : d+1 < count f i U)
    (e : l < V) (y : i ∈ Q l) : ¬ Tiny (Q l) := by
  obtain ⟨k,s,m,eq⟩ := selected (show 0 < count f i U by omega)
  have u := up m s
  have p : Deep n f d k := deepen h.old s m (by omega)
  obtain ⟨b,r⟩ := h.saved _ p
  have m₁ := r.mem.mp m
  have v : Q b ⊆ Q l := h.new.sorted.nested (Nat.zero_le _)
    (le_of_not_gt (fun a => by have := (earlier y m₁).mpr a; have := r.count i m; omega)) e m₁ y
  exact fun w => t k s (tiny_sub (r.area.symm ▸ v) ⟨i,m⟩ w)

theorem unposted (r : Read (orderTag n g) 0 xs) (e : V = xs.length)
    (m : ∀ l < V, i ∈ Q l → ¬ Tiny (Q l)) (π : Fin n → ℤ) :
    posted (Fold.fold xs) π i = π i := by
  rw [posted,add_eq_left,changeBy]
  apply List.sum_eq_zero
  intro y t
  obtain ⟨u,p,rfl⟩ := List.mem_map.mp t
  obtain ⟨a,b⟩ := List.mem_filter.mp p
  have o := (domains xs).1.subset (List.mem_map_of_mem (f:=Slip.domain) a)
  obtain ⟨k,h,w⟩ := (names_read r).lists o
  rw [List.length_map,← e] at h
  refine ite_eq_right (fun q => m _ h (w.symm ▸ q) ?_)
  rw [w]
  exact of_decide_eq_true b

end Logbook
end NR15.Root.High
