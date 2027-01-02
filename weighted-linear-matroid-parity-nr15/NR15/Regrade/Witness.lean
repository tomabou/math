import NR15.Regrade.Index
import NR15.Wall.Arrival
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Regrade

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR15.Shoal
variable {T cap e f : ℕ} {b₁ b₀ : Bank.New F n}
  {book : Mem Chain.Strip} {Z₀ Z₁ : Chain.Desk F} {δ μ : ℝ}

open NR53.Branched.Restart
structure Witness (g : Fin n → Fin n) (a : Layout p S n)
    (old newer : Mem Bool) (out : Raise.Done F) : Prop where
  overlap : ∃ α q P B, ∃ (X : List (Fin n)),
    Kept (orderTag n out.2.1).Known true 0 α (leafValues n out.1) q (shades n out.1) P B ∧
    out.2.1.1 = α.nodes ∧ Contained g α ∧
    X.Perm (a.order (chosen p old ∆ chosen p newer)) ∧
    Height.Limited (orderTag n out.2.1) α X (56*((chosen p old ∆ chosen p newer).card:ℤ)+8)

theorem occur (b : Lower τ A c L (chosen p s.input.next) l z x s K B)
    (a : Wall.Arrival τ A L c (chosen p s.input.old) (chosen p s.input.next)
      (currentPin n z) (evalAt n z.1.1.1.2) K B C)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K B)
    (t : Separate (realm τ) (currentPin n z) (piles n z))
    (m : Observe (chosen p s.input.next) (chosen p s.input.old) (chosen p s.input.next))
    (p₀ : changeOf τ x (slips z) = 1)
    (issuer : Issuer F) (g : HotSolves solver) :
    Witness (currentPin n z) (Branched.layout τ) s.input.old s.input.next (s.changes solver) := by
  obtain ⟨α,Q,B₀,D,h,v⟩ := b.board
  obtain ⟨w,β,P,A₁,G,C₁,O,y⟩ := h.hot_renewed m b.small issuer g
  obtain ⟨_,z₁⟩ := v.linked h y
  rw [p₀,Gauge.relabel_one] at z₁
  obtain ⟨X,l,r⟩ := a.limited u t z₁ y.joined.sites y.joined.motion.gauge w h.holds.cost
  obtain ⟨T,k⟩ := z₁.kept
  exact ⟨β,P,T,A₁,X,k,z₁.size,z₁.sub,l,r⟩
set_option quotPrecheck false

variable (v₀ : Trip τ A c L l v d old newer labels z x K M P R W H m solver y u book k t B ν G D)
local notation "X₀" => source τ z x old newer P R
local notation "s₀" => batch n d p H v old newer (Shoal.floor d y) x
local notation "out₀" => ((s₀).changes solver)
local notation "g₀" => destination ν s₀ out₀
local notation "init₀" => Descent.initial X₀ K
local notation "low₀" => bottom solver u D (Shoal.floor d y) x s₀ labels

local notation "z₀" => Shoal.floor d y
include v₀

theorem Trip.arrived :
    ∃ Y, Desk τ z₀ x u Y ∧
      Wall.Arrival τ A L c (chosen p old) (chosen p newer)
        (currentPin n z₀) (evalAt n (z₀).1.1.1.2) u.matrix Y (readable n x) := by
  obtain ⟨_,_,h⟩ := v₀.job.ready
  obtain ⟨Y,w,j,r⟩ := Wall.arrive (p₁:=X₀) (R:=K) (W:=M) v₀.job.traced v₀.job.exterior
    h.roots h.physical.symm v₀.map
  have t := v₀.floor.lower.showAt
  have s := v₀.floor.lower.desk
  refine ⟨Y,⟨?_,s.separate,s.leaf,s.side,j.symm⟩,?_⟩
  · rw [t.owner,t.price,t.pile,t.equate h.rows]
    exact w
  · rw [t.owner,t.price];exact r

set_option maxHeartbeats 1100000 in
theorem Trip.witness (issuer : Issuer F) (g : HotSolves solver) :
    Witness u.owner (Branched.layout τ) old newer out₀ := by
  obtain ⟨_,_,h⟩ := v₀.job.ready
  obtain ⟨Y,a,b⟩ := v₀.arrived
  have v := v₀.floor.lower
  have e := v.showAt
  have r : Lower τ A c L (chosen p newer) l z₀ x s₀ u.matrix Y :=
    Shoal.partition (P:=P) (H:=H) (W:=W) h a e v₀.books v.bound v₀.size.label
  have j := e.equate h.rows
  have i : Thick (Meter.system u) := Shoal.route v₀.map v₀.job.plain
  rw [← e.owner]
  exact occur (s:=s₀) (solver:=solver) (τ:=τ) (B:=Y) r b a.roots a.separate h.observe (prior_clean e v₀.books a j i).1 issuer g



end NR15.Regrade
