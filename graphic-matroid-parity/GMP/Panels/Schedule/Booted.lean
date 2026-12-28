import GMP.Panels.Schedule.Opening
import GMP.Panels.Schedule.OwnerPrice
import GMP.Panels.Boot

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

attribute [local irreducible] charts pack

open Commit


open Colors Stack GMP.Cost

def allot (n m : ℕ) : Finset ℕ :=
  GMP.Panels.Cuts.Setup.unused (6*GMP.Tree.capacity n m)

noncomputable def atStart (ε : Bool) := (h.emptyBag.view ε).initial

def frozenInput (ε : Bool) : Commit.Draft :=
  (((ε,k+1),6*GMP.Tree.capacity n m),h.charts,h.pack)

theorem booted (ε : Bool) (small : k ≤ n+1) :
    ∃ P : h.Calendar, ∃ flags store timing paid,
      Commit.boot (h.frozenInput ε) =
        (((((h.folder ε h.blankLedger,timing),h.book flags),store),h.pack.1.2),paid) ∧
      Rep (h.atStart ε) store ∧
      h.emptyBag.files ε (h.folder ε h.blankLedger) (h.book flags) ∧
      Timing.Present P.scheme P.ranks GMP.Panels.Cuts.Setup.initial
        (allot n m) timing ∧
      paid + bills h.lists (h.folder ε h.blankLedger) P.scheme
        GMP.Panels.Cuts.Setup.initial (allot n m) ≤ 1300*numRows n m + 174 := by
  have seed : Seed.Fits h.pack.1.1 (h.atStart ε) := by
    rw [atStart,h.empty_front]
    exact h.seed_fits
  obtain ⟨flags,store,timing,paid,run,rep,on,⟨scheme,ranks,start⟩,cost⟩ :=
    Commit.boot_spec (ε,k+1) seed (h.cuts_valid small) h.inverse_input
  let P : h.Calendar := ⟨_,scheme,ranks,start.count,start.items,start.units⟩
  refine ⟨P,flags,store,timing,paid,run,rep,⟨_,_,rfl,rfl,h.empty_ledger ε,?_⟩,
    start.present,?_⟩
  · intro r
    exact (iff_of_eq (congrArg (· = true) (on r))).trans ((h.emptyBag.view ε).keeps r)
  change paid + (unspent h.lists h.blankLedger +
    relay scheme GMP.Panels.Cuts.Setup.initial (allot n m)) ≤ _
  have future := h.unspent_bound h.blankLedger
  have coupons := start.price
  rw [(h.empty_ledger ε).size] at future
  rw [h.table_size] at coupons cost
  rw [h.raw_size] at cost
  unfold allot numRows numRecords at *
  omega

end GMP.Panels.FrozenChart

