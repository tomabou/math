import GMP.Rays.Answer
import GMP.Rays.Tags
import GMP.Room.Read
import GMP.Room.Install
import GMP.Tour.History.Width

/-!
# Single current-tree requests in a shared workspace

Only the scalar order is forwarded to the rank reader. The original
rows, the column directory, and the preloaded actual probes stay in
the workspace throughout.
-/

namespace GMP.Rays

open GMP.Queries.Digit GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode

variable {E X Y : Type} {n m c d i j k : ℕ}
  {reader : E → Digit} {e : E} {rank : ℕ → ℕ}

abbrev Payload := ℕ × Contact.Question

def issue (z : Payload × Contact.Details) : Order :=
  ((z.1.1,request (z.1.2.1.1,z.2)),z.2.2)

def issueCode : Formula Bit issue := by fixed_formula [tagBoth]

def arrange (z : Payload) := issue (z,Contact.presented z.2)

def orderCode : Formula Bit arrange :=
  (Formula.focus (h := fun z : Payload => z.2) (.snd .arg) Contact.presentCode).save issueCode

variable {W : Type}

def inputs (w : Room.Static W) (c : Panels.Commit.Cell) : Payload :=
  let p := w.2.1.1
  (p.1.1,(p.2.1.1,(p.2.2.2,w.1),w.2.2),c)

def send (f : E → Digit) (z : Room.Workspace W E × Panels.Commit.Cell) :=
  Cost.bind (orderCode.run (inputs z.1.1 z.2)) fun u =>
    keep z.1 (evaluate (f z.1.2) u)

theorem send_checked (fetch : RankReader Bit reader) :
    Checked Bit (send (W := W) reader) := by
  have view : View Bit (fun z : Room.Workspace W E × Panels.Commit.Cell =>
      inputs z.1.1 z.2) := by unfold inputs; certify_cost
  have move : Move Bit (fun z : (Room.Workspace W E × Panels.Commit.Cell) × Order =>
      (z.1.1.1,z.1.1.2,z.2)) := by certify_cost
  have back : Move Bit (fun z : Room.Static W × E × Bit =>
      ((z.1,z.2.1),z.2.2)) := by certify_cost
  exact .bind (orderCode.check.input view)
    (.input move (.output (.frame (evaluate_checked fetch)) back))

def engine (W : Type) (fetch : RankReader Bit reader) : Room.Contact W E :=
  ⟨send reader,send_checked fetch⟩

end GMP.Rays

/-!
# Cost and value from the same rank computation
-/

namespace GMP.Rays

open GMP.Queries.Digit GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode

variable {E X Y : Type} {n m c d i j k : ℕ}
  {reader : E → Digit} {e : E} {rank : ℕ → ℕ}

structure Charges where
  plan : ℕ
  planMax : ∀ z, (orderCode.run z).2 ≤ plan
  arc : ℕ
  arcMax : ∀ z, (arcCode.run z).2 ≤ arc
  finish : ℕ
  finishMax : ∀ z, (amendCode.run z).2 ≤ finish

theorem charges : Nonempty Charges := by
  obtain ⟨b,l⟩ := orderCode.bounded
  obtain ⟨d,r⟩ := arcCode.bounded
  obtain ⟨k,h⟩ := amendCode.bounded
  exact ⟨b,l,d,r,k,h⟩

def Charges.quote (C : Charges) (c : ℕ) :=
  C.plan + (2*couplePrice C.arc c + C.finish + 4) + 1

theorem Charges.affine (C : Charges) (c : ℕ) :
    C.quote c = C.quote 0 + 8*c := by
  unfold quote couplePrice fee
  omega

end GMP.Rays

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

namespace Bag

variable {h} (B : h.Bag) {ε : Bool} {P₁ P₂ : Pole}
  {T : Plugs.Cache} {F : Commit.Face (Flag n m)} {o₁ o₂ : Flag n m}

open GMP.Rays GMP.Refresh
variable {α β : Ticket} {u v : Couple} {rank : ℕ → ℕ}

open GMP.Reduction.ArrayCode

variable {E₀ : Type} {reader : E₀ → Digit} {ρ : Digit} {a₀ c₀ : ℕ}
  {D₀ : Contact.Details}

theorem InHand.evaluated_s {B : h.Bag} (live : B.InHand false c₁ c₂ D₀)
    (lib : Valid h L) (T₀ : Tree.Chart G s R)
    (showing : Tour.Realizes G B.activeAt rot rank)
    (read : Tour.ReadsRank (Tour.room n m) c₀ ρ rank)
    (C₀ : Rays.Charges) :
    let z := Rays.evaluate ρ ((n,Rays.request (R,D₀)),D₀.2)
    z.1 = B.table c₁ c₂ ∧ z.2 ≤ 2*couplePrice C₀.arc c₀ + C₀.finish + 4 := by
  have l := B.tickets T₀ lib live.left.live live.left.units
  have r := B.tickets T₀ lib live.right.live live.right.units
  obtain ⟨eq,pay⟩ := Rays.evaluate_spec read l.bound r.bound C₀.arcMax C₀.finishMax
    D₀.2.1 D₀.2.2
  refine ⟨eq.trans ?_,pay⟩
  rw [B.stamped_product showing l r,live.left.live.formula live.right.live lib live.tie,
    live.clipped,live.raw]

theorem corrected (C₀ : Rays.Charges) (lib : Valid h L)
    (stored : Materialized (k,L,h.pack.1.1) S) (base : Tree.Chart G s R)
    (page : h.Cached F T) (u : Preloaded F o₁) (v : Preloaded F o₂)
    (l : B.sense false o₁.2) (first : h.rank o₁.2 = d+1)
    (r : B.sense false o₂.2) (second : h.rank o₂.2 = d)
    (showing : Tour.Realizes G B.activeAt rot rank)
    (read : Tour.ReadsRank (Tour.room n m) c₀ ρ rank) :
    let z := (n,(R,(h.pack.1.1,S),T),d,address o₁,address o₂)
    let w := Rays.orderCode.run z
    let sol := Rays.evaluate ρ w.1
    sol.1 = B.table (h.upperPort (h.namesAt.atFlag o₁)) (h.lowerPort (h.namesAt.atFlag o₂)) ∧
      w.2 + sol.2 + 1 ≤ C₀.quote c₀ := by
  have test := B.presentation lib stored base page u v l first r second
  rw [presentCode.value] at test
  obtain ⟨eq,pay⟩ := test.evaluated_s lib base showing read C₀
  dsimp only
  rw [Rays.orderCode.value]
  exact ⟨eq,Nat.add_le_add_right (Nat.add_le_add (C₀.planMax _) pay) _⟩

end Bag
end GMP.Panels.FrozenChart

/-!
# From current ranks to the adjacent contact contract

The evaluation leaves the complete workspace unchanged. In
particular the credit of the search index does not pay any part
of the per-entry rank cost.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

namespace Bag

variable {h} (B : h.Bag) {ε : Bool} {P₁ P₂ : Pole}
  {T : Plugs.Cache} {F : Commit.Face (Flag n m)} {o₁ o₂ : Flag n m}

open GMP.Rays GMP.Refresh
variable {α β : Ticket} {u v : Couple} {rank : ℕ → ℕ}

open GMP.Reduction.ArrayCode
variable {E₀ : Type} {reader : E₀ → Digit} {e₀ : E₀} {c₀ : ℕ} {ε₀ : Bool}

def Sees (f : Digit) (c : ℕ) : Prop :=
  ∃ rot rank, Tour.Realizes G B.activeAt rot rank ∧ Tour.ReadsRank (Tour.room n m) c f rank

theorem visible_read (fetch : Tour.RankReader Bit reader) (C₀ : Rays.Charges)
    (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (base : Tree.Chart G s R)
    (funds : Commit.Funds E₀) (room : C₀.quote c₀ ≤ funds.price)
    (ready : ∀ v, funds.valid v → B.Sees (reader v) c₀) (pts : Tour.Points) (p : W) :
    (B.view false).ReadsAt (Rays.engine W fetch) funds (h.stems L R pts p) S := by
  intro d lim i j li hi lj hj f pi pj cache good v valid
  obtain ⟨rot,rank,showing,read⟩ := ready v valid
  obtain ⟨eq,pay⟩ := B.corrected C₀ lib stored base good pi pj li hi lj hj showing read
  refine ⟨rfl,⟨valid,?_⟩,eq⟩
  exact (Nat.add_le_add_right (pay.trans room) _).trans_eq (Nat.add_comm _ _)

theorem sees_snapshot {q bits day : ℕ} {r : Tour.History.Times}
    {data : Tour.History.Data}
    (ok : Tour.History.Snapshot G q bits day rot B.activeAt r data) :
    B.Sees (Tour.History.current data) (Tour.History.travelCost bits+3) :=
  ⟨_,_,ok.now,ok.current_spec⟩

end Bag
end GMP.Panels.FrozenChart

/-!
# The entry tariff for the S registry

The directory may have extra data for the simultaneous searches. Its
invariant need only supply the current time slice for the rank reader.
-/

namespace GMP.Rays

open GMP.Queries.Digit GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode

variable {E X Y : Type} {n m c d i j k : ℕ}
  {reader : E → Digit} {e : E} {rank : ℕ → ℕ}

open GMP.Tour.History

theorem Charges.long_history (C : Charges) (hn : 0 < n) :
    C.quote (travelCost (32*Time.width n)+3) ≤ (C.quote 0 + 120000)*Time.width n^2 := by
  have a := Time.width_pos hn
  have le : Time.width n ≤ Time.width n^2 := Nat.le_self_pow (by decide) _
  have base := Nat.le_mul_of_pos_right (C.quote 0) (a.trans_le le)
  have bill : travelCost (32*Time.width n)+3 ≤ 15000*Time.width n^2 := by
    unfold travelCost
    ring_nf
    omega
  rw [C.affine,add_mul]
  omega

end GMP.Rays

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

open GMP.Reduction.ArrayCode GMP.Rays

namespace RegistryPlan

variable {h} {V : Type} {H : Dispatch.Service V} (N : h.RegistryPlan false H)
   {reader : V → Digit}

theorem history_law (fetch : Tour.RankReader Bit reader) (C₀ : Rays.Charges)
    (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (base : Tree.Chart G s R) (pts : Tour.Points) (p : W)
    {c₀ : ℕ} (fee : C₀.quote c₀ ≤ d)
    (track : ∀ B x, N.valid B x → B.Bounded false → ∀ u,
      (B.view false).initial.Refines u → (B.view false).virtual.Accurate u →
      ∀ v, (N.catalog B x).valid u v → B.Sees (reader v) c₀) :
    N.ProbeLaw (Rays.engine W fetch) (h.stems L R pts p) S d := by
  intro B x ok bound u low exact₀
  exact B.visible_read fetch C₀ lib stored base (funds (N.catalog B x) u d) fee
    (track B x ok bound u low exact₀) pts p

end RegistryPlan

end GMP.Panels.FrozenChart
