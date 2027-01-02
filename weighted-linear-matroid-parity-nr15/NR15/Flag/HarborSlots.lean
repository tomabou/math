import NR15.Flag.Harbor
import NR15.Flag.SlotComplete

/-! The mixed coordinates form an independent permutation on
the nonpivot part of each active physical component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front NR53.Skew NR53.Skew.Hubs NR53.Packing Finset Matrix Module
open NR15.Root.Tags NR15.Tier.Tree NR15.Run NR15.Tier NR15.Root
open Numerical Course Sight Summit NR53.Branched
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N m : ℕ}
  {z₀ : NR53.Branched.Depot F} {M : Fold.Panel F} {y : Publication F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
  {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M (Branched.start z₀ 0) τ f)
  {ξ : Fold.Slot (Branched.start z₀ 0) → BasisAt F N} {γ : Fold.Slot (Branched.start z₀ 0) → TagAt N} {ψ : BasisAt F N}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {z : Course.State F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
  {f₀ : Fin N → Prop} (stack : Stacked R (Branched.start z₀ 0) P)
  [Fintype U] [Fintype H] [DecidableEq H]
  [Fintype (Pillar R f₀)]
  (q : Calendar A τ f pay (Front.paint N (Branched.start z₀ 0).1.1) R (evalAt N (Branched.start z₀ 0).1.1.1.2) (piles N (Branched.start z₀ 0)) P (others R f₀) Q)
  (safe : Safe Q (others R f₀))
  (eq : ∀ i, y 0 i = Q (R.ofAxis i))
  (done : Course.Finished r.sound M y (Front.paint N (Branched.start z₀ 0).1.1) (Course.count N) z ξ γ ψ)
  {d : Pillar R f₀ → Ledger F N (Fin m)} {θ : ∀ l, (d l).Slot → Fin N}
  (g : ∀ l, Vault.Registered (Branched.start z₀ 0) y (Front.paint N (Branched.start z₀ 0).1.1) M z ψ (R.hub l.val) (d l) (θ l))
local notation "v₁" => load M z N (Level.count (Branched.start z₀ 0))
local notation "s₁" => Front.paint N (Prod.fst (Prod.fst (Branched.start z₀ 0)))
variable {B : Pillar R f₀ → Prop} {U₀ : Mem Bool}
local notation "X₁" => Branched.start z₀ 0
local notation "p₁" => (((v₁),U₀) : Dock F)
local notation "c₁" => Atlas.chosen ψ U₀
local notation "m₁" => (view (p₁))


def Mask (B : Pillar R f₀ → Prop) (U₀ : Mem Bool) :=
  ∀ i : Fin N, U₀ i.val = false ↔ Mixed.Raw B i

def align (θ : ∀ l, (d l).Slot → Fin N) (l : Pillar R f₀) (a : Fin (d l).n) :=
  θ l (some a)

variable (w : Mask B U₀)

include r stack eq g in
theorem valid : Row.Valid d Q z₀ := fun i => ((g i).retrieve r stack eq).1

include stack g
theorem home (l : Pillar R f₀) (a : (d l).Slot) : R.ofAxis (θ l a) = l.val := by
  have b := (Slice.start stack).cell (R.own l.val) (Nat.zero_le _)
  exact show θ l a ∈ grove R l.val by rw [b]; exact (g l).inside a

theorem own (l : Pillar R f₀) (a : Fin (d l).n) :
    R.ofAxis (align θ l a) = l.val ∧ align θ l a ≠ R.hub l.val :=
  ⟨home stack g l _,fun e => Option.some_ne_none _
    ((g l).inj (e.trans (g l).pivot.symm))⟩

include w in
theorem switched (l : Pillar R f₀) (h : B l) (a : Fin (d l).n) :
    U₀ (align θ l a).val = true :=
  Bool.eq_true_of_not_eq_false fun b =>
    (own stack g l a).2 (((w _).mp b) l h (own stack g l a).1)

include r q eq in
theorem cover (l : Pillar R f₀) (i : Fin N)
    (o : R.ofAxis i = l.val) (a : i ≠ R.hub l.val) :
    ∃ b, align θ l b = i := by
  have h := Ledger.total q ((g l).retrieve r stack eq).1
  have k := (show (d l).n+1 = Fintype.card (d l).Slot by simp [Ledger.Slot]).trans h
  obtain ⟨u,p⟩ := exact_space (θ:=θ l) (j:=i) (by
      intro j; simpa only [mem_filter,mem_univ,true_and] using home stack g l j) (g l).inj k (by
      simpa only [mem_filter,mem_univ,true_and] using o)
  cases u with
  | none => exact (a (p.symm.trans (g l).pivot)).elim
  | some b => exact ⟨b,p⟩

omit stack in
theorem color (l : Pillar R f₀) (a : Fin (d l).n) :
    Tags.tint z₀ (align θ l a) = decide ((d l).tint a = 1) := by
  rw [Tags.tint,Summit.paint_ok,(g l).color]
  rfl

end NR15.Flag.Ordered.Bottom.Pass.Harbor
