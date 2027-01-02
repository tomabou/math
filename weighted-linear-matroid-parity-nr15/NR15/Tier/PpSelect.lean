import NR15.Tier.PoColumn
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}

namespace Segments
variable {r₀ : Fin (ends u).1}

open Phys.Reader.Collect.Balance
variable {M : Mem (Front.Pile F)} {j : Fin (ends u).1} {i : Fin n}

variable {h : Plan n u} {g : Positive n u} {rack : Rack F}


theorem Certified.snapshot (v : Certified h g (beginAt u j.val) rack)
    (m : Uses n u.1.2 M) (d : Shaped n u w.val) (o : Covers u j w) :
    let x := stage u M j rack
    Snapshot (schedule h g) w (x.images w.val) (x.trail w.val) (x.vector w.val) :=
  ⟨v.live_card o,v.lit_card o,v.holder o,v.card_fee o,v.col m d o,
    v.leaf o,v.branches o⟩

namespace Stage

def selections (x : Stage F) : Mem Selector :=
  tab (0,0) x.width (fun i => let t := max (x.entered i) (x.base+1); (t,2*t))

end Stage

def picks (u : Supply F) (M : Mem (Front.Pile F)) (w : Fin u.1.2.1) :=
  (stage u M (home u w) (start (skin u))).selections

theorem picked (h : Plan n u) (g : Positive n u)
    (r : w.val = x.val+1) (e : (schedule h g).band x = (schedule h g).band w)
    (i : Fin n) (a : i ∈ field n u w) (b : (schedule h g).base x = x ∨ i ∉ field n u x) :
    picks u M w i.val = (w.val,pageAddress w) := by
  have t := covered (u:=u) w
  have z : home u x = home u w := e
  have t' : Covers u (home u w) x := z ▸ covered x
  have l : beginAt u (home u w).val ≤ x.val := t'.1
  have q := entrance g h.width (home u w) i
  have d := (q.2.2 _ t.1 t.2).mp (mem_filter.mp a).2
  have y : max (enter u (home u w).val i.val) (beginAt u (home u w).val+1) = w.val := by
    rcases b with b | b
    · rw [Schedule.base,e] at b
      have m : beginAt u (home u w).val = x.val := congrArg Fin.val b
      omega
    · have m : x.val < enter u (home u w).val i.val :=
        lt_of_not_ge fun v => b (mem_filter.mpr ⟨mem_univ _,(q.2.2 _ t'.1 t'.2).mpr v⟩)
      omega
  rw [picks,Stage.selections,tab_in _ _ (show i.val < (stage u M (home u w) (start (skin u))).width from i.isLt.trans_eq h.width.symm)]
  dsimp only
  rw [at_enter h,at_base,y]
  rfl

theorem retained (e : (schedule h g).band x = (schedule h g).band w) :
    picks u M w = picks u M x := by
  rw [picks,picks,show home u x = home u w from e]

end Segments
end Fast
end NR53.Recovery.Mid.Fir
