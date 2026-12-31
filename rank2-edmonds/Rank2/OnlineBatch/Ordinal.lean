import Rank2.OnlineBatch.ReadBits
import Rank2.OnlineBatch.Initialize

/-! Build both directions of a local ordering by computing predecessor
counts. A cardinality passed as a scalar parameter avoids traversing
the underlying multiset on each test. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large CompactIndex
variable {m n c : ℕ} {G : Finset (Fin m)} {A : Wire}

def zeroIndex (i : G) : Fin G.card :=
  ⟨0,Finset.card_pos.mpr ⟨i,i.property⟩⟩

def clipped (i : G) (n : ℕ) (hn : n=G.card) (x : ℕ) : Fin G.card :=
  if h : x<n then ⟨x,h.trans_eq hn⟩ else zeroIndex i

theorem clipped_eq (i : G) (n : ℕ) (hn : n=G.card) (x : ℕ) :
    clipped i n hn x = CompactIndex.convert G i x := by
  subst n;rfl

@[macro_inline] def predecessors (G : Finset (Fin m)) (i : G)
    (hc : 8 ≤ c := by decide) :
    EC (CompactIndex.predecessors (W:=A) G i) c 2 := by
  emit_ec [@EC.countAll]

@[macro_inline] def indexAt (G : Finset (Fin m)) (i : G) (n : ℕ) (hn : n=G.card)
    (hc : 8 ≤ c := by decide) : EF (rankOne (W:=A) G i) c 13 := by
  rw [rankOne]
  refine EF'.bind (view:=id) (a:=2+1+3+1+1+2+1) (b:=1) ?_ ?_
  · rw [← hn]
    exact (EF.readBits n 0 (by omega)).runOn (predecessors G i hc)
  intro x
  rw [← clipped_eq i n hn]
  exact EF.note (EC.addr _ (by omega)) _

abbrev PositionMap (G : Finset (Fin m)) := Slots G (Fin G.card)
abbrev LocationMap (G : Finset (Fin m)) := Slots (Fin G.card) G

@[macro_inline] def indices (G : Finset (Fin m)) (n : ℕ) (hn : n=G.card)
    (hc : 18 ≤ c := by decide) :
    EF' (ranks (W:=A) G) (Slots.view id) c 7 :=
  (EF.initialize (p:=rankOne G) zeroIndex
    (fun i => indexAt (c:=14) G i n hn (by decide))).mono hc le_rfl

@[macro_inline] def compareAt (r : PositionMap G) (j : Fin G.card) (i : G)
    (hc : 4 ≤ c := by decide) :
    EC (CompactIndex.same (W:=A) (Slots.view id r) j i) c (limit (Fintype.card G)+0+1) := by
  let p := fun k : Fin G.card => Tests.both
    (.le (.number k.val) (.number j.val) : Code A Flag)
    (.le (.number j.val) (.number k.val))
  exact EC.pull (c:=c) (a:=0) (p:=p) (v:=id) r i (fun _ => by unfold p;emit_ec)

end Rank2.Online.Batch
