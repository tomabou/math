import GMP.Evolution.Plan
import GMP.Rays.History

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode

theorem RankReader.right {F E X : Type} [Field F] [DecidableEq F] {f : E → Digit}
    (h : RankReader F f) : RankReader F (fun z : X × E => f z.2) := by
  have mv : Move F (fun z : (X × E) × ℕ => (z.1.1,z.1.2,z.2)) := by certify_cost
  have back : Move F (fun z : X × (E × ℕ) × ℕ => (((z.1,z.2.1.1),z.2.1.2),z.2.2)) :=
    by certify_cost
  exact .input mv (.output (.frame h) back)

end GMP.Tour

namespace GMP.Records.Machine

open GMP.Panels GMP.Queries

variable {E : Type} (cpu : Machine E)

def atRank (s : Posts.State cpu.engine.sys) := Tour.History.current s.2.2.2.2.2.2.2

theorem atRank_checked : Tour.RankReader Bit cpu.atRank :=
  Tour.History.checkedCurrent.right.right.right.right.right.right.right

end GMP.Records.Machine

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {J K : h.Peak} {p : h.Loose}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}
variable {aux : Type} {cpu : Records.Machine aux} {env : Records.Desk aux} {ℓ ℓ' : Tracks.Ledger G} {Z : Commit.Positions (Row n m)}
  {ids : Array ℕ} {data : Tour.History.Data} {sel : ℕ} {ban : Classes.Ban}

namespace Study
variable {h} (F : h.Study cpu)
variable {send : Records.Editor aux} {charge : ℕ} {bits : Array Bool}
  {q : aux} {Y : (B.view false).Day Z}
namespace Motion

variable {F} (motion : F.Motion send charge)

variable (start : F.Daily h.emptyBag ℓ)

theorem probe (points : Tour.Points) (u : W) (pay : cpu.fee.entries.quote
    (Records.Fees.visit (Time.width n)) ≤ d) :
    (motion.registry start).ProbeLaw (Rays.engine W cpu.atRank_checked)
      (h.stems F.library F.rows points u) F.store d := by
  apply (motion.registry start).history_law cpu.atRank_checked cpu.fee.entries F.lib F.stored
    F.base points u pay
  rintro _ ⟨B,x,daily⟩ rfl bound v low acc y ok
  change Posts.Good (F.date daily.diary).site v y at ok
  obtain ⟨z,_,_,state⟩ := ok.unpack
  have eq : y.2.2.2.2.2 = z := congrArg (fun t => t.2.2) state.env_eq
  have read := (F.contents daily.diary state.env).2
  rw [Records.Machine.atRank,eq]
  exact ⟨_,_,daily.diary.today,read⟩

end Motion
end Study
end GMP.Panels.FrozenChart
