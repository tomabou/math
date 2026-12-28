import GMP.Evolution.Advance

namespace GMP.Records

def feeAt (n k charge i : ℕ) :=
  if i < k then 102 else charge + (2*k+1)*Queries.Tracks.cost (Time.width n) + 2

def expense (n k charge : ℕ) :=
  k*104 + (charge+(2*k+1)*Queries.Tracks.cost (Time.width n)+4)

theorem expense_eq (n k charge : ℕ) :
    ∑ i ∈ Finset.range (k+1), (feeAt n k charge i + 2) = expense n k charge := by
  rw [Finset.sum_range_succ]
  have eq : ∑ i ∈ Finset.range k, (feeAt n k charge i+2) = k * 104 := by
    calc
      _ = ∑ _i ∈ Finset.range k, 104 := Finset.sum_congr rfl fun i hi =>
        by rw [feeAt,ite_eq_left (Finset.mem_range.mp hi)]
      _ = _ := by simp
  rw [eq,expense,feeAt,ite_eq_right (lt_irrefl k)]

end GMP.Records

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
variable (daily : F.Daily B ℓ) (Y : (B.view false).Day Z)
  (pairs : Corridor.Paired (k+1) Z) (future : F.Daily (B.next Y) ℓ')
  (step : ℓ.Following ℓ') (lo : ((B.next Y).view false).initial.Refines D₁)

noncomputable def bank (i : ℕ) := if i ≤ k then
  (F.date daily.diary).reserve else (F.date future.diary).reserve

include pairs step lo in
theorem update (lt : i < k+1) (old : motion.holds B ℓ Z i env) (bits : Array Bool) :
    let v := (Records.writer send).run (env,descriptor (h.book bits) Z i)
    v.2 + bank daily Y future (i+1) ≤ Records.feeAt n k charge i + bank daily Y future i ∧
      if i+1 < k+1 then v.1.2 = false ∧ motion.holds B ℓ Z (i+1) v.1.1
      else v.1.2 = true ∧ Posts.Change F.batch.plan (F.date daily.diary).site
        (F.date future.diary).site D₁ v.1.1 := by
  obtain ⟨q,ids,D,pre,seen,rfl⟩ := old
  have e := motion.edit Y pairs lt pre bits
  simp only [bank,ite_eq_left (show i ≤ k by omega),Records.feeAt]
  by_cases before : i < k
  · rw [ite_eq_left (by omega : i+1 < k+1)] at e
    obtain ⟨no,next,fee⟩ := e
    simp only [ite_eq_left before,ite_eq_left (by omega : i+1 ≤ k),
      ite_eq_left (by omega : i+1 < k+1),Records.writer_wait send no]
    exact ⟨by omega,True.intro,_,_,_,next,seen,rfl⟩
  have last : ¬ i+1 < k+1 := by omega
  rw [ite_eq_right last] at e
  obtain ⟨yes,ok,ed,bound,fee⟩ := e
  have result := advance daily Y pairs future step lo ok seen ed bound
  simp only [ite_eq_right before,ite_eq_right (by omega : ¬ i+1 ≤ k),
    ite_eq_right last,Records.writer_finish send yes]
  have bill := result.2
  exact ⟨by omega,True.intro,result.1⟩

end Motion
end Study
end GMP.Panels.FrozenChart
