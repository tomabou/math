import NR15.Bay.Door
import NR15.Cedar.Strict
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cove



open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest NR53.Branched.Rescan.Renew
open NR15.Root.High.Logbook NR15.Cedar
variable {P : Branched.Sheet F} {B : Raise.Batch F} {out : Raise.Done F}
  {cost : Fin p → ℤ} {R : Request F} {z₀ : Cabinet F} {u₀ : Mem Bool} {k₀ : ℕ} 
  {D : Matrix (Fin n) (Fin n) F} {X : Tableau F} {β : Spin.Structure (Fin n)}

def Regular (R : Request F) :=
  Certified (refresh R).1.width (refresh R).1 ∧
  ∀ [NeZero (refresh R).1.width], Distinct (refresh R).1.width (refresh R).1.tape

theorem regular [NeZero n] (h : Feed.Position P B a)
    (u : Raise.Finished B a A cost L J l out)
    (v₁ : Restitch.Played (orderTag n out.2.1) (Set.range a.leg) (leafValues n out.1))
    (v₂ : Distinct n out.2.1) (v₃ : Sorted n out.2.1)
    (v₄ : ∀ i : Fin n, out.1.1.2.1 i.val = true ↔ i.val < d) :
    Regular (Feed.receive P out) := by
  let Y := Feed.receive P out
  obtain ⟨f,t,g,y⟩ := h.seat
  have loc : Locates Y.1 a f := t
  have lit (j : ↥S) : Y.2.1.1.2.1 (a.unit j).val = true :=
    (congrFun u.tint _).trans (h.lit j)
  have gray (j : ↥S) : Y.2.1.1.2.1 (f (.inr j,true)).val = g :=
    (congrFun u.tint _).trans (y j)
  obtain ⟨α,q,b⟩ := u.archive
  obtain ⟨_,ν,e,w₀,_⟩ := loc.place lit ⟨g,gray⟩ cost J
  rw [← b.sites.zone] at v₁
  refine ⟨Cedar.station (R:=Y) w₀ b v₁ v₃ v₄,dist_station (R:=Y) w₀ b ?_⟩
  intro
  exact v₂

theorem canonical (h : Feed.Posted A w L J S l P out n d)
    (e : Regular (Feed.receive P out)) (g : P.2.1.1.1 = p) :
    Canonical (Feed.result P out).1.1 ∧ Cedar.Unique (Feed.result P out).1.1 := by
  have f := (h.complete g).1
  let m := Feed.repaired P out
  have u : Certified m.1.width m.1 :=
    Cedar.refold (U:=copy (Feed.receive P out)) (s:=out.2.2.1) e.1
  have y : ∀ [NeZero m.1.width], Distinct m.1.width m.1.tape := by
    intro d
    letI : NeZero (refolded (copy (Feed.receive P out)) out.2.2.1).1.width := d
    apply dist_refold (U:=copy (Feed.receive P out)) (s:=out.2.2.1)
    intro h₁
    exact @e.2 h₁
  exact ⟨Cedar.restore h.valid u f,
    dist_archive (y:=m.1) (v:=m.2.1) (c:=m.2.2) f (Rounds.summed_after m) u y⟩


end NR15.Cove
