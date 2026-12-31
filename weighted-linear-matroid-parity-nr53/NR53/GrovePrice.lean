import NR53.GroveFinish
import NR53.DuskPrice

/-! The list of revisited axes and both groupings describe the next stage. -/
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
variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}
variable {u₄ : Bundle.Directory} {g₄ : Log.Book} {side₁ : Bool} {B₄ : Finset (Fin n)}
  {t₇ : Filing} {handle : Reserve.Shelf}
variable {u₈ : SortedSides} {u₉ : SortedSides} {s₇ : Reserve.Shelf}

section

def Regime (w : Look R x P) (z : Layers) :=
  LiveGroups w.guide.stage.pin z.1 ∧ SortedFor w w.guide.stage.pin z.2

def finishInput (_w : Look R x P) (z : Layers) (a : SplitState) (g : Log.Book)
    (r : Reserve.Shelf) (u : Reserve.Strand.Routes) : Ending :=
  ((x.1.1.1.1.1.2,z),a,(g,r),u)

include y in
theorem Scanned.after_valid (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (q : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card)
    {z : Layers} {a : SplitState}
    (o : Regime w z) (v : LiveGroups w.childHub a.1)
    (f : ListsAxes a.2 (splitting w)) (h : RoutesFor w y b₃ tables) (u₀ : ActiveRead y g) :
    Regime y (afterRun (finishInput w z a g (c.changesAt s roots) tables)) := by
  obtain ⟨d₁,d₂⟩ := v.combine y h
  exact ⟨d₁,p.final_sorted y o.1.toFiled o.2 r q b f d₂ u₀ d₁.toFiled⟩

end

/-! Charge only members of genuinely changed classes, plus the existing event frontier. -/
section

include y in
theorem Scanned.after_price (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (roots : Ids)
    (z : Layers) {a : SplitState}
    (v : LiveGroups w.childHub a.1) (f : ListsAxes a.2 (splitting w))
    (h : RoutesFor w y b₃ tables) (g : Log.Book) :
    afterFee (finishInput w z a g (c.changesAt s roots) tables) ≤
      3*(areaCost w + y.relabeled.card + c.surcharge roots) := by
  have q := h.price y v.folders
  have t := (v.combine y h).2.length
  have m := f.length
  have e := (Nat.le_mul_of_pos_right _ c.speed_pos).trans (p.front_charge y r roots)
  change listCost a.1.2.1 tables.2.1 + a.2.1.1 + (regroup a.1 tables).2.1.1 +
    (c.changesAt s roots).1.1 + 1 ≤ _
  unfold areaCost
  omega

end

/-! The scan pays the actual two additional runs, carrying unspent credit to the next stage. -/
section

def groupRoom (w : Look R x P) (β h S C M A : ℕ) (ρ : Fin n → ℕ) (q : Finset ℕ) :=
  RoomFor w β h S C M ρ q + A*axisReserve w

def GroupFund (c : w.ScanEnv) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (C M K A : ℕ) (g : Log.Book)
    (s : Pause F) (q : ℕ) :=
  ∃ T, Log.Shows c.height T g y.dye y.ranksIn (w.nextOrder y v) ∧
    g.1.2 = (fileOf s).1.2 + #(extrasOf y v) ∧
    q + groupRoom y c.β c.height c.speed C M A (w.nextOrder y v) T ≤
      groupRoom w c.β c.height c.speed C M A c.ρ c.allocated + K*c.changes

include y in
theorem Funded.groups (f : Funded c y d₀ C M' K g s t) (b : roots.1 ≤ w.openingRoots.card)
    (p : Denotes x n ζ) (o : Ordered n x) (g₀ : Held.Frame F)
    (r : j ≤ D'*(areaCost w+1))
    (l : k ≤ E'*(areaCost w+y.relabeled.card+c.surcharge roots)) :
    GroupFund c y d₀ C (M'+(D'+E')) (K+(D'+E')) (D'+E') g s (j+(t+k)) := by
  obtain ⟨T,u,v,a⟩ := f
  refine ⟨T,u,v,?_⟩
  have h : 1 ≤ c.surcharge roots :=
    (c.speed_pos.trans_le c.physical_floor).trans_le (Nat.le_add_right ..)
  have y₁ := Nat.mul_le_mul_left (D'+E') (drop_reserve y p o g₀)
  have y₂ := Nat.mul_le_mul_left (D'+E') (surcharge_plus (c:=c) y b)
  have d := Nat.mul_le_mul_left D' h
  unfold groupRoom RoomFor
  unfold RoomFor at a
  linarith only [a,r,l,y₁,y₂,d,Nat.zero_le (D'*y.relabeled.card)]

end

end NR53.Front.Look.ScanEnv
