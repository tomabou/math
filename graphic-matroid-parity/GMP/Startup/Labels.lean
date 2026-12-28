import GMP.Startup.Build
namespace GMP.Records

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack

open GMP.Shell.Meta

def office (h : FrozenChart G s t k a) (L : Trail.Library) (w : W) (v : Tour.History.Data)
    (U : Plugs.Store) := (Shelf.static h L w v U,Shelf.resident h (Shelf.policy n k) false v)

def Indexed (b : ℕ) (W : Type) :=
  ∀ x : Shelf.Office W, (marks x).1.size = (Shelf.ledger x.1).size ∧
    (∀ i < (Shelf.ledger x.1).size, (marks x).1[i]? = some (deposit (fromOffice (x,i)))) ∧
    (marks x).2 ≤ 5 + (Shelf.ledger x.1).size * (b+7)

theorem indexed (W : Type) : ∃ b, Indexed b W :=
  Shelf.develop_spec (Classes.blank Tracks.blank) (nameCode (W := W))

variable {b : ℕ}

theorem logged (law : Indexed b W)
    (permit : Fin (numRows n m) → Four.Pattern → Prop) :
    h.Logged U permit (marks (office h L w v U)).1 := by
  obtain ⟨size,read,_⟩ := law (office h L w v U)
  refine ⟨size.trans h.row_count,?_⟩
  intro r
  have lt : r.val < (Shelf.ledger (office h L w v U).1).size := r.isLt.trans_eq h.row_count.symm
  refine ⟨.base,.inl rfl,?_⟩
  rw [Classes.table,read _ lt]
  exact h.deposited U r

theorem copy_spec (stored : Plugs.Materialized (k,L,h.pack.1.1) U) :
    let x := copies (office h L w v U)
    x.1 = (h.pack.1.1,U) ∧ x.2 ≤ 12+16*numRows n m := by
  have l := Kernel.duplicate_spec Shell.Meta.blank h.pack.1.1
  have r := Kernel.duplicate_spec Plugs.empty U
  change U.size = h.pack.1.1.size ∧ _ at stored
  have fee : 5+8*h.pack.1.1.size+(5+8*U.size)+2 ≤ 12+16*numRows n m := by
    rw [stored.1,h.row_count]
    omega
  dsimp only [copies,Kernel.two,Cost.bind,ret,office,Shelf.static,Shelf.ledger,Shelf.source]
  rw [l.1,r.1]
  exact ⟨rfl,by omega⟩

theorem sizes (sh : Budget.Shape n m k) :
    Bounds.Input n m (2*k+1) (Tracks.dates n (2*k+1)) :=
  ⟨sh.vertices,sh.pairs,sh.dense,sh.simple,Nat.succ_pos _,sh.length_le,
    Nat.succ_le_succ (Nat.div_le_self _ _),Nat.succ_pos _⟩

end GMP.Records
