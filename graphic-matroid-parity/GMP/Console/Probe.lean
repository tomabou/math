import GMP.Console.Mount

/-!
# Both ends of a cached adjacent test

A flag can refer to the ordinary virtual entry or to an actual
exit held in one of three primed positions.  The result of the
same scalar selector is admissible in all these cases.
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
  {L L' : Trail.Library} {P : Tour.Points} {w₀ w' : W}
  {z : E} {d : F.D} {y : F.Y} {rot rank : ℕ → ℕ}
  {S : Plugs.Store} {R : Array Tree.Row} {T : Records.Tables}

local notation "env" => (((h.stems L' a.rows P w',d),y),z)

variable {cache : Plugs.Cache} {f : Commit.Face (Flag n m)}
  {o₁ o₂ : Flag n m} {V : Type} {scope : Console.Focus V (Console.Desk F)}
  {v : V} {b : Bool}

theorem allowed_slot (lib : Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (page : h.Cached f cache) (hit : Preloaded f o₁)
    (live : B.sense true o₁.2) (shape : b = false → 0 < h.rank o₁.2) :
    Thick.Allowed B b (h.namesAt.atFlag o₁)
      (Plugs.select (((h.pack.1.1,S),cache),b,address o₁)) := by
  refine ⟨?_,?_,h.flagged lib stored (page o₁ hit) (B.known live) b shape⟩
  · rwa [Scene.address_row]
  rwa [Scene.address_row]

theorem read_slots (acc : Thick.Accurate F get c reader p e h L' P w')
    (lib : Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (known : F.Known h d) (good : F.Good B rank y)
    (day : Tour.Realizes G B.activeAt rot rank)
    (vr : Tour.ReadsRank (Tour.room n m) (Thick.price p e n) (reader z) rank)
    (page : h.Cached f cache) (l : Preloaded f o₁) (r : Preloaded f o₂)
    (left : B.sense true o₁.2) (right : B.sense true o₂.2)
    (level : h.rank o₁.2 = h.rank o₂.2 + 1) :
    Posts.Reads F.entry env
      (Console.slot (((h.pack.1.1,S),cache),false,address o₁),
        Console.slot (((h.pack.1.1,S),cache),true,address o₂))
      (B.table (h.upperPort (h.namesAt.atFlag o₁)) (h.lowerPort (h.namesAt.atFlag o₂)))
      (F.cost n) := by
  have le := B.allowed_slot (b:=false) lib stored page l left (by omega)
  have ri := B.allowed_slot (b:=true) lib stored page r right (by simp)
  have eq : h.rank (h.namesAt.atFlag o₁).row = h.rank (h.namesAt.atFlag o₂).row + 1 := by
    rwa [Scene.address_row,Scene.address_row]
  have q := acc.entry known good day vr le ri eq
  simp only [Scene.address_row] at q
  exact q

def Current (F : Thick.Device W E) (reader : E → Digit) (p e : ℕ)
    (L : Trail.Library) (P : Tour.Points) (w₀ : W) (v : Console.Desk F) :=
  ∃ d y z rot rank, v = (((h.stems L a.rows P w₀,d),y),z) ∧
    F.Known h d ∧ F.Good B rank y ∧ Tour.Realizes G B.activeAt rot rank ∧
    Tour.ReadsRank (Tour.room n m) (Thick.price p e n) (reader z) rank

theorem visibleT (acc : Thick.Accurate F get c reader p e h L' P w')
    (lib : Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (scope : Console.Focus V (Console.Desk F)) (funds : Commit.Funds V)
    (pay : Console.quote F n ≤ funds.price)
    (ready : ∀ v, funds.valid v →
      B.Current F reader p e L' P w' (scope.split v).2) :
    (B.view true).ReadsAt (Console.mount F scope) funds (h.stems L a.rows P w₀) S := by
  intro i _ j k l left r right f loaded hit cache page v valid
  obtain ⟨d,y,z,rot,rank,eq,known,good,day,vr⟩ := ready v valid
  have test := B.read_slots acc lib stored known good day vr page loaded hit l r
    (left.trans (congrArg (· + 1) right.symm))
  have read := Console.consult_spec (a:=(S,h.stems L a.rows P w₀,cache))
    (cell:=(i,address j,address k)) rfl (scope.reads eq test)
  simp only [Console.mount,read.1]
  refine ⟨True.intro,⟨valid,?_⟩,rfl⟩
  exact (Nat.add_le_add_right (read.2.trans pay) _).trans_eq (Nat.add_comm _ _)

end GMP.Panels.FrozenChart.Bag
