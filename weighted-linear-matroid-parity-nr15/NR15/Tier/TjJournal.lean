import NR15.Tier.TiJournal
import NR53.InitLabPeriodNormalize
import NR15.Root.MdPressed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

variable {m : Menu n}

open Branched.Rescan.Period

variable [NeZero n] {x : Cabinet F} {V : Grid F} {τ : Account n}
  {J : Matrix (Fin n) (Fin n) F}
  {H U : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {Y : H → FamilyOut F (Fin n)} {W : Set H}

open Spin.Fold Spin.Deferred.Mixed Spin.Deferred.Nested Branched
variable {r μ : Fin n → Fin n} {xs : List (Slip F (Fin n))} {ζ : Upper (Fin n)}

open Actual.Gauge Reduce.Peel
variable {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {κ : Replace.Packet F}

structure Shaved (root μ : Fin n → Fin n) (π p s : Fin n → ℤ) (γ : Upper (Fin n))
    (P : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (κ : Replace.Packet F) (R : Reduce.Peel.State F) (ζ : Upper (Fin n))
    (Q : FamilyOut F (Fin n)) (A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  trace : Reduce.Peel.Trace n κ R.1
  tape : Upper.Kept (orderTag n R.1).Known false 0 ζ root (rawFee n R.2.2) p s Q A₁
  length : R.1.1 = ζ.nodes
  change : Mixed.Across γ ζ
  lower : Admissible root μ (rawFee n R.2.2) s ζ
  parallel : Parallel Q P
  wide : Wide n R.1
  ripe : Ripe ζ
  outside : ∀ i ∉ γ.zone, rawFee n R.2.2 i = π i
  stored : ∀ K : Form F (Fin n → F), Spin.physical (forestForm K A₁) =
    Repair.transport (axisChange μ R.2.1) (Spin.physical (forestForm K A₀))
  unit : IsUnit (axisChange μ R.2.1)
  valid : ∀ i : Fin n, (R.2.1 i.val).2.2 = 0 ∨ (R.2.1 i.val).1 = (μ i).val
  fixed : ∀ i ∈ ζ.hidden, (R.2.1 i.val).2 = (1,0) ∧ rawFee n R.2.2 i = π i
  sums : ∀ i j, μ i = j → μ j = i → rawFee n R.2.2 i + rawFee n R.2.2 j = π i + π j
  peeled : ∃ xs : List (Slip F (Fin n)), ∃ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F),
    Fold.Partners μ xs ∧ PairProduct xs E ∧ A₀ = E.trans A₁

set_option maxHeartbeats 1500000 in
theorem Admissible.trimmed (r : Admissible root μ π s γ)
    (tape : Upper.Kept (orderTag n κ).Known false 0 γ root π p s P A₀)
    (length : κ.1 = γ.nodes) (odd : ∀ i, s i % 2 = 1) (fee : ∀ i, π i = fees i.val) :
    ∃ ζ Q A₁, Shaved root μ π p s γ P A₀ κ (trim n κ fees) ζ Q A₁ := by
  obtain ⟨xs,k,_,u,Y,Q,v,h,pa⟩ := Mixed.forest tape odd
  have left := r.along h
  have wide := left.large
  obtain ⟨Z,B,E,j,g,t₀,b₀⟩ := Mixed.strip v wide odd
  have old := length.trans k.symm
  have path := Reduce.stack u old
  have d := v.partners wide left.swaps
  let R := trim n κ fees
  have f : Reduce.Peel.Gathers μ (Fold.fold xs) π R :=
    Reduce.Peel.gather path d (fun i => (fee i).symm)
  have pc : rawFee n R.2.2 = Fold.posted (Fold.fold xs) π := funext f.2.2
  have av : axisChange μ R.2.1 = byPair μ (totalMix μ (twos (Fold.fold xs))) :=
    congrArg (byPair μ) (funext fun i => (f.2.1 i).1)
  refine ⟨Z,Q,B,?_⟩
  change Shaved _ _ _ _ _ _ _ _ _ R _ _ _
  refine ⟨⟨xs,⟨old,u⟩,f.1⟩,?_,f.1.1.trans g.length,h.trans j,?_,pa,
    Reduce.Peel.wide f.1,log_ripe g,?_,?_,?_,fun i => (f.2.1 i).2,?_,?_,
    ⟨_,_,d,t₀,b₀⟩⟩
  · rw [pc]
    exact g.kept f.1.2
  · rw [pc]
    exact (left.posted v).along j
  · intro i e
    rw [pc,Fold.posted,no_change v.under (by rw [h.zone];exact e),add_zero]
  · intro K
    rw [av,b₀]
    exact (raw_cut t₀ d (B.trans (pairing K))).symm
  · rw [av]
    obtain ⟨_,_,b⟩ := Actual.Gauge.inverse t₀ d
    exact ⟨⟨_,_,mul_eq_one_comm.mp b,b⟩,rfl⟩
  · intro i u
    rw [j.hidden] at u
    obtain ⟨a,b⟩ := Mixed.untouched (v.external wide) d (i:=i) (fun g => g u)
    rw [(f.2.1 i).1,a,pc,Fold.posted,b,add_zero]
    exact ⟨rfl,rfl⟩
  · intro i j e c
    rw [pc]
    exact Mixed.pair_sum d e c

theorem Shaved.motion (r : Shaved root μ π p s γ P A₀ κ R₀ ζ Q A₁) {l : List (Fin n)}
    (closed : ∀ i ∈ l, μ i ∈ l) : A₀ (term F l) = A₁ (term F l) := by
  obtain ⟨xs,E,d,t₀,b₀⟩ := r.peeled
  have h : Fold.Whole xs l := by
    intro a ha i hi e
    obtain ⟨v,_,m⟩ := d a ha
    rw [v] at hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl
    · exact e
    exact m ▸ closed _ e
  rw [b₀,LinearEquiv.trans_apply,t₀.fixed h]

end Release
end NR53.Repair.Actual.Middle.Veil
