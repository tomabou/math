import NR15.Tier.PpSelect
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


abbrev Compiled (F : Type) := Stage F × ℕ × Mem Selector × Mem (Mem Card) × Grid F

def compile (x : Stage F) : Compiled F :=
  (x,key x.raw x.base x.r,x.selections,launch x.cuts,launch (x.makeValues x.indices))

def center (c : Compiled F) (t : ℕ) :=
  if c.1.base = t then c.2.1 else c.1.head

def versionAt (c : Compiled F) (t : ℕ) :=
  Packing.storeSeed (Packing.seed c.1.width (center c t) c.1.head
    (store (c.2.2.2.1 t) c.1.width (c.1.clockCard t)) c.1.raw.2.2.2.2
    (store (c.2.2.2.2 t) c.1.head 1) (c.1.trail t))

def headerAt (c : Compiled F) := Packing.junction F c.1.width c.2.2.1

theorem Certified.center_first (v : Certified h g (beginAt u j.val) rack) :
    key (skin u) (beginAt u j.val) rack = chief u (beginAt u j.val) := by
  unfold chief key
  change vote u.1.1 (code u (beginAt u j.val) rack) = _
  congr 1
  funext i
  by_cases p : i < u.1.1
  · rw [code,code,tab_in _ _ p,tab_in _ _ p,
      show rack.1 i = _ from v.labels ⟨i,p.trans_eq h.width⟩]
    rfl
  rw [code,code,tab_out _ _ (le_of_not_gt p),tab_out _ _ (le_of_not_gt p)]

theorem Certified.center_read (v : Certified h g (beginAt u j.val) rack)
    (o : Covers u j w) :
    center (compile (stage u M j rack)) w.val = chief u w.val := by
  rw [center,compile]
  dsimp only
  rw [at_base,at_head]
  by_cases e : beginAt u j.val = w.val
  · rw [ite_eq_left e,←e];exact v.center_first
  let q := schedule h g
  have p : q.base w ≠ w := by
    rw [Schedule.base,show q.band w = j from unique o]
    exact fun z => e (congrArg Fin.val z)
  obtain ⟨x,f,b⟩ := q.predecessor p
  rw [ite_eq_right e,q.crown f b,same_pivot h g o.1 o.2]

theorem Certified.page (v : Certified h g (beginAt u j.val) rack)
    (o : Covers u j w) :
    let x := stage u M j rack
    versionAt (compile x) w.val = Packing.storeSeed
      (Packing.seed n (chief u w.val) (pivot u w.val) (x.images w.val)
        u.2.2.2.2 (x.vector w.val) (x.trail w.val)) := by
  let x := stage u M j rack
  change Packing.storeSeed (Packing.seed x.width (center (compile x) w.val) x.head
    (x.images w.val) u.2.2.2.2 (x.vector w.val) (x.trail w.val)) = _
  rw [show x.width = n from h.width,v.center_read o,show x.head = _ from at_head j,
    same_pivot h g o.1 o.2]

theorem header (h : Plan n u) (o : Covers u j w) :
    headerAt (compile (stage u M j rack)) = Packing.junction F n (picks u M w) := by
  rw [picks,unique o]
  change Packing.junction F u.1.1 _ = _
  rw [h.width]
  rfl

end Segments
end Fast
end NR53.Recovery.Mid.Fir
