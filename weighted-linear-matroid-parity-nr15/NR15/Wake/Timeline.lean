import NR15.Wake.Deliver
import NR15.Regrade.Simulate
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
set_option quotPrecheck false

variable (v₀ : Trip τ A c L l v d old newer labels z x K M P R W H m solver y u book k t B ν G D)
local notation "X₀" => source τ z x old newer P R
local notation "s₀" => batch n d p H v old newer (Shoal.floor d y) x
local notation "out₀" => ((s₀).changes solver)
local notation "g₀" => destination ν s₀ out₀
local notation "init₀" => Descent.initial X₀ K
local notation "low₀" => bottom solver u D (Shoal.floor d y) x s₀ labels


variable {Xty : Type} {m₀ : ℕ} {twin : Grid F × Grid F} {row : Grid F}

structure Recovery (X : Meter.Source F n) (g : Actual.Middle.Target F Xty n)
    (book : Mem Chain.Strip) (u u' : Bank.Old F n) (b₀ b₁ : Bank.New F n) (k t : ℕ)
    (key : Mem ℕ) (fee : ℕ) : Prop where
  steps : ∃ L hw charge miss, Ascent.Rise X g book 0 u' u k t b₀ b₁ L hw charge miss ∧
    Journal.Stores (Ridge.deck n b₁.state) L key ∧
    (∀ Y, Reach.Cover X Y → miss Y ≤ 32*(X.hit.toFinset.card*Deposit.depth X)) ∧
    fee = Volume.fallen X.scale L + charge
  budget : Balance.load X.scale (Ridge.deck n b₁.state) + fee ≤
    Balance.load X.scale (Meter.system u') + Deposit.extra X

local notation "input₀" => Snow.loaded n d labels out₀ twin row
local notation "levels₀" => Journal.levels n (low₀).state

include v₀ in
set_option maxHeartbeats 1250000 in
theorem timeline (y₀ : 0 ≤ δ) (a : Ascent.Shape X₀ g₀ N m₀ j₀)
    (b : Handoff.Twin d n (transport D u.matrix) twin)
    (c₀ : Mouth.Lists row n R (Bank.Signals D u.rows))
    (p₀ : 0 ≤ μ) (p₁ : Deposit.multiplier δ N R j₀ ≤ μ) :
    ∃ b₁, ∃ Z₁ : Chain.Desk F, ∃ T key fee, Result τ A c L l v d old newer labels z x K P R t s₀ solver ν G b₁ ∧
      Frost.Snapshot b₁.state Z₁.1 ∧ Handoff.Twin d n (Bank.surface init₀ b₁) Z₁.2.1 ∧
      Mouth.Lists Z₁.2.2 n R b₁.rows ∧ Flake.rebuild δ ((book,k),input₀) Z₁ T ∧
      Recovery X₀ g₀ book u init₀ low₀ b₁ k t key fee ∧
      Flake.noted_run δ (((book,k),input₀),n,levels₀) (Z₁,key) (T+k*n) ∧
      Duration P z b₁.state μ T (Deposit.cost X₀ N m₀ (extra p old newer)) n := by
  have f : Bank.Good g₀ u low₀ := v₀.floor.good 0 (fun _ _ => 0)
  obtain ⟨v₁,r⟩ := f.holds
  obtain ⟨M₁,e,_⟩ := r.table
  let y₁ : Chain.Desk F := ((low₀).state,twin,row)
  have s : Chain.Filled d R u low₀ y₁ := ⟨rfl,b,c₀⟩
  have l : Flake.Same y₁ input₀ := ⟨Snow.base e b.fst,rfl⟩
  have h := v₀.floor.terms
  obtain ⟨_,_,_,_,_,q⟩ := Ascent.Rise.make v₀.map h.color f
  have v := finish v₀ q
  have o : Peak.Fit X₀ g₀ G u low₀ := v₀.floor.fit 0 (fun _ _ => 0)
  have t₀ := Strand.load o v₀.size.pair v₀.map.ends.2
  obtain ⟨y₂,cr,Z₁,z₁,key,T,j,m,w₀,m₁,w₁,u₁⟩ :=
    Deposit.deliver q y₀ a v₀.size.floor h o t₀ v.cover s p₀ p₁ l
  have e₁ := m.snap
  rw [j.1] at e₁
  refine ⟨_,_,_,_,_,v,e₁,?_,?_,m₁,⟨⟨_,_,_,_,q,w₀,cr,rfl⟩,y₂⟩,w₁,u₁⟩
  · rw [← m.rest];exact j.2.1
  rw [← m.rest];exact j.2.2

end NR15.Regrade
