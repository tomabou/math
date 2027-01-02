import NR15.Root.HiArrival
import NR15.Root.HiWeight
import NR15.Bar.File

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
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

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)} {b₀ : ℕ}
  {β γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {Q P : Fin n → ℤ}
  {z₀ : Cabinet F} {d₁ : Gap (Fin n)}
  {ν' : Reprice.Task (Ordinary.Name p S) n}
open NR53.Repair

variable {c₁ : Postorder.Split.Table} {bit : Mem Bool} {Y : Grid F}

open NR53.Branched.Rescan.Renew NR53.Phys.Bands
variable {k₀ : ℕ}
local notation "pack₀" => Feed.repaired (sheet r p z v l l X) (pressed n z₀ x)

theorem collect_ready (a : Bar.File τ z₀ x d) :
    Catalog n z₀ (slips z₀) ∧ Level.Sound n z₀ := by
  obtain ⟨K,M,q,e⟩ := a.forest
  obtain ⟨_,j⟩ := Middle.detach a.width a.proper q a.separate a.leaf a.side e
  obtain ⟨_,_,_,k,_,_⟩ := j.saved
  have c := a.reader.ready
  change Collect.Rapid.Good (Repair.printed z₀).1.1 (Roll.layer z₀) at c
  rw [a.width] at c
  have y : Level.count z₀ ≤ n := a.rows.trans_le a.high
  exact ⟨⟨(Cedar.legal k j.size).valid (Canopy.collected (z:=Roll.layer z₀) a.width),Cedar.extracted c⟩,
    a.width,y,a.proper,a.ordered,Bar.upper a.ordered q y⟩

set_option maxHeartbeats 1450000 in
theorem arrival_measure (b : Receipt τ A w L J l v d k₀ z₀ x)
    (j₀ : Branched.Filed τ B π z)
    (y : ReaderReady n z₀ (prior n z₀ x).1 (prior n z₀ x).2)
    (u₀ : Feed.Posted A w L J S l (sheet r p z v l l X) (pressed n z₀ x) n d) :
    MeasuredBy n z₀ (Branched.start (convert pack₀).1 0) := by
  let R := Feed.receive (sheet r p z v l l X) (pressed n z₀ x)
  have e : IdentityAt τ R := ⟨j₀.length,rfl,rfl,b.holds.names,b.holds.mask.one,
    fun _ _ => rfl,fun _ => rfl,fun _ => j₀.head _⟩
  have q : SortedAt n d R := by
    refine e.sort b.bound ?_
    intro i
    change readColors n x i = true ↔ i.val < d
    rw [b.tint]
    exact decide_eq_true_iff
  have p₀ := Bar.received b y
  obtain ⟨a₀,t₀⟩ := collect_ready p₀
  have v₀ := u₀.complete rfl
  let a := stageJob n (prior n z₀ x).1 (prior n z₀ x).2
  have f : Outline n (prior n z₀ x).2 R.2.2 :=
    Outline.trans (g:=a.1) ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩ (Outline.job a)
  let s := (pressed n z₀ x).2.2.1
  exact weigh_out (pack:=pack₀) a₀ t₀ (p₀.trace b.holds)
    (f.trans (q.trace (c₁:=s))) v₀.1 v₀.2.1 (q.rates (c₁:=s)).1 u₀.valid

end Logbook
end NR15.Root.High
