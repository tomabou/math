import GMP.Console.Decoder

/-!
# Virtual positions of both columns under T
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input
open GMP.Cost GMP.Queries GMP.Queries.Tracks GMP.Panels.Commit
open scoped Classical

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit}
  {a : Frozen.Archive} {h : FrozenChart G s t k a} {ε : Bool}
  {W : Type} {get : Shelf.Get W} {q : Delta.Room W} {u : Commit.Ledger}
  {r w r₃ : Row n m} {D : Front (Row n m)} {sel : ℕ} {ban : Classes.Ban}

attribute [local irreducible] pack

variable (B : h.Bag)

open GMP.Trail GMP.Reduction.ArrayCode

variable {E : Type} {reader : E → Digit} {F : Thick.Device W E} {p e : ℕ}
  {L L' : Trail.Library} {P : Tour.Points} {w' : W}
  {z : E} {d : F.D} {y : F.Y} {rot rank : ℕ → ℕ}
  {S : Plugs.Store} {R : Array Tree.Row} {T : Records.Tables}

local notation "env" => (((h.stems L' a.rows P w',d),y),z)

theorem allowed_virtual (lib : Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (live : B.sense true r) (b : Bool) (pos : b = false → 0 < h.rank r) :
    Thick.Allowed B b (h.token r) (Plugs.access ((h.pack.1.1,S),b,r.val)) :=
  ⟨live,pos,h.virtual_access lib stored (B.known live) b pos⟩

theorem read_entryT (acc : Thick.Accurate F get c reader p e h L' P w')
    (lib : Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (known : F.Known h d) (good : F.Good B rank y)
    (day : Tour.Realizes G B.activeAt rot rank)
    (vr : Tour.ReadsRank (Tour.room n m) (Thick.price p e n) (reader z) rank)
    (l : B.sense true r) (u : B.sense true w) (level : h.rank r = h.rank w + 1) :
    Posts.Reads F.entry env
      (Console.face ((h.pack.1.1,S),false,r.val),Console.face ((h.pack.1.1,S),true,w.val))
      ((B.view true).virtual.A r w) (F.cost n) := by
  rw [B.corner l u level]
  exact acc.entry known good day vr (B.allowed_virtual lib stored l false (by omega))
    (B.allowed_virtual lib stored u true (by simp)) level

theorem gatherT {scale : ℕ} {row : Tracks.Badge}
    (acc : Thick.Accurate F get c reader p e h L' P w')
    (lib : Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (known : F.Known h d) (good : F.Good B rank y)
    (day : Tour.Realizes G B.activeAt rot rank)
    (vr : Tour.ReadsRank (Tour.room n m) (Thick.price p e n) (reader z) rank)
    (seen : T = cells h S R)
    (l : B.sense true r) (u : B.sense true w) (same : h.rank r = h.rank w)
    (live : B.sense true r₃) (level : h.rank r = h.rank r₃ + 1)
    (id : row.1 / scale = r₃.val) :
    Posts.Reads (Console.decode F scale) (env,T) (B.inquiry true r w sel ban,row)
      (r₃.val,((B.view true).virtual.A r r₃,(B.view true).virtual.A w r₃),false,false)
      (Console.cost F n) := by
  have left := B.read_entryT acc lib stored known good day vr l live level
  have right := B.read_entryT acc lib stored known good day vr u live (same.symm.trans level)
  refine Console.reports_spec (d:=scale) (table:=T) (a:=(B.inquiry true r w sel ban,row))
    ?_ left right
  rw [seen]
  simp only [Console.format,id]
  rfl

end GMP.Panels.FrozenChart.Bag
