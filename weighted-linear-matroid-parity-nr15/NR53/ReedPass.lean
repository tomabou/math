import NR53.ReedExact
import NR53.TwigExact
import NR53.ReedCost
import NR53.ReedAttach

/-! Combine opening and activation costs without increasing the coefficient of the tree potential. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}
open Reserve.Strand

section

def RoomFor (w : Look R x P) (β h S C K : ℕ) (ρ : Fin n → ℕ) (q : Finset ℕ) :=
  C*storage w β h S ρ q + K*(w.dueSum*S)

def Funded (c : w.ScanEnv) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (C K L : ℕ) (g : Log.Book)
    (s : Pause F) (q : ℕ) :=
  ∃ T, Log.Shows c.height T g y.dye y.ranksIn (w.nextOrder y v) ∧
    g.1.2 = (fileOf s).1.2 + #(extrasOf y v) ∧
    q+RoomFor y c.β c.height c.speed C K (w.nextOrder y v) T ≤
      RoomFor w c.β c.height c.speed C K c.ρ c.allocated + L*c.changes

theorem Financed.record (a : Financed c y d₀ C K g s t) (q : roots.1 ≤ w.openingRoots.card)
    (b : τ ≤ k*c.surcharge roots) :
    Funded c y d₀ C k (K+k) g s (t+τ) := by
  obtain ⟨T,u,v,p⟩ := a
  refine ⟨T,u,v,?_⟩
  have z := Nat.mul_le_mul_left k (surcharge_plus (c:=c) y q)
  unfold RoomFor
  unfold fundsAt at p
  linarith only [p,z,b]

include y in
theorem Scanned.key_fee {u₀ u₁ : ℕ} (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (roots : Ids)
    (a : u₀ ≤ C*frontCost (c.source s) (c.poolAt s) roots)
    (b : u₁ ≤ K*((c.changesAt s roots).1.1+1)) :
    u₀+u₁ ≤ (C*2+K)*c.surcharge roots := by
  have v := (Nat.le_mul_of_pos_right _ c.speed_pos).trans (p.front_charge y r roots)
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (a.trans (Nat.mul_le_mul_left C (p.front_cost y r roots)))
    (b.trans (Nat.mul_le_mul_left K v))

end

/-! Preserve the physical scan while appending the exact activation changes. -/
def withChanges (p : Code F (Packet F) (Summary F))
    (q : Code F (Packet F × Summary F) (Reserve.Shelf × ChangeSet)) :
    Code F (Packet F) (RecordOut F) :=
  (Code.id.pair p).seq (Code.snd.pair q)

theorem withChanges_run (p : Code F (Packet F) (Summary F))
    (q : Code F (Packet F × Summary F) (Reserve.Shelf × ChangeSet)) (b : Packet F) :
    let z := p.run b
    let e := q.run (b,z.1)
    (withChanges p q).run b = ((z.1,e.1),z.2+e.2) := by
  simp only [withChanges,Code.run,zero_add]

theorem Scanned.record (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (a : Log.Listed roots w.openingRoots)
    (q : roots.1 ≤ w.openingRoots.card) (g₀ : Financed c y d₀ C K g s τ)
    {C₀ K₀ j₀ j₁ : ℕ} (d : j₀ ≤ C₀*frontCost (c.source s) (c.poolAt s) roots)
    (f : j₁ ≤ K₀*((c.changesAt s roots).1.1+1)) :
    Funded c y d₀ C (C₀*2+K₀) (K+(C₀*2+K₀)) g s (τ+(j₀+j₁)) ∧
      Flips w.ranksIn y.ranksIn (flipLists c.tree g (c.changesAt s roots).1) := by
  refine ⟨g₀.record y q (p.key_fee y r roots d f),?_⟩
  obtain ⟨_,z,_⟩ := g₀
  exact p.flip_exact y r a q z

end NR53.Front.Look.ScanEnv
