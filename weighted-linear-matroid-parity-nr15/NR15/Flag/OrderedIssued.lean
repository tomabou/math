import NR15.Flag.OrderedProjection
import NR15.Flag.LaneCollect

/-! Every order event and every price event has the prescribed
mark transfer for the current physical heavy arm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open Pf.Tag.Setting
namespace TF
variable [Fintype L] [DecidableEq F]
    (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))

variable {d b}
    {r : Report d} {rev : Revision r} {ls : Fin r.seq.length → Finset L}
    {own : z.Tops → Set L}
    (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
    (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
    (acct : Account q (z.boss ⁻¹' T) pay own)
    (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
    {j : Fin N}
    (member : j ∈ stems z b.val) (diff : j ≠ R.hub k)
    {heavy : Cells d → Prop}
    (heads : ∀ i, heavy (pole d b i))
    (priority : Priority (input d) (post d) (start d) (order d) r.seq heavy)

open NR15.Root.Flag
variable {e : Cells d → ℕ} {a : ℕ} {H₀ : Finset (Cells d)}
    {v : Cells d → Cells d → F} {σ : Roster.Sheet F}
    (g : Wires.Honors (input d) (post d) (start d) (order d) H₀ e
      (charcoal d) (wages d) a r.seq σ.2.1 v σ.2.2)
    (set : ∀ i, pole d b i ∈ H₀)


local notation "pos" => locus g set
variable [Nonempty (Wing d b)]
  (l : Linked σ e H₀ r.seq (pole d b) (ordinal d b) (wireKey d b) (locus g set))
  (tone_binary : ∀ i, tones d i = tone (charcoal d i))
  (tint : ∀ i, r.tint i = tone (Wires.palette σ.2.1.1 i.val))
  (price : ∀ i, r.price i = Wires.rates σ.2.1.1 i.val)
local notation "C₀" => Linked.braid l g

variable {X : ∀ i, Fin (d i).n → Fin N → F}
    {a₀ : Mem F} {i₀ : Wing d b}
    (base : ∀ j, a₀ (e j) = Shadow.source d X j)
    (idle : Wires.odd σ.2.1 (e (pole d b i₀)) = false)
local notation "upper₀" => p (R.hub k) + ((Prod.fst (h (R.hub k)) : ℕ) : ℤ)
local notation "Z₀" => Roster.board σ
local notation "Rev₀" => revised g set l tone_binary tint price
local notation "W₁" => wireKey d b

def issued (z : Roster.Board F) (α β r : ℤ) (m : Mem F) : Lane.Meta F :=
  (z,Roster.pivot (z,r,m),α,β,r)
local notation "α₁" => Drain.before R p h (R.hub k)
local notation "β₁" => Drain.before R p h (z.hubs.hub b.val)
local notation "R₀" => issued Z₀ α₁ β₁ upper₀ a₀
variable {j₀ L₀ k₁ : ℕ}

include l price in
theorem rate_at (i : Wing d b) : Roster.rate Z₀ (W₁ i) = grade d b i := by
  rw [cost_at g set l price,grade_eq]
  exact (r.fee _ _ (l.first i).seen).symm

theorem group_count : Lane.count R₀ = (C₀).stack.1 := rfl

include price in
theorem when_priced (u : j₀ < (C₀).stack.1) :
    Lane.grade R₀ j₀ = grade d b ((C₀).route.entry j₀) := by
  have h := (l.indexed g).loc _ ((C₀).entries.bounds _ u)
  change Roster.rate Z₀ ((Roster.live σ).2 ((C₀).stack.2 j₀)) = _
  have e : (Roster.live σ).2 ((C₀).stack.2 j₀) = W₁ ((C₀).route.entry j₀) := h
  rw [e,rate_at g set l price]

include price in
theorem priced_iff (u : j₀ < (C₀).stack.1) :
    Lane.priced R₀ j₀ ↔ (C₀).payByPrice (grade d b) α₁ β₁ j₀ := by
  rw [Lane.priced,when_priced g set l price u]
  rfl

include l price in
theorem issued_order (u : Lane.orderHit R₀ L₀ (W₁ i₀)) : tracks C₀ L₀ i₀ := by
  obtain ⟨m,x,t,q⟩ := u
  exact ⟨_,x,⟨t,mt ((priced_iff g set l price x).mpr) q⟩,((l.placed g _).mp m).2⟩

include l price in
theorem issued_price (u : Lane.priceHit R₀ k₁ (W₁ i₀)) :
    atPrice C₀ (Lane.which (Lane.count R₀) k₁) i₀ := by
  obtain ⟨m,_,t,q⟩ := u
  refine ⟨m,(priced_iff g set l price m).mp t,?_⟩
  exact (rate_at g set l price _).symm.trans
    (q.trans (when_priced g set l price m))

include l price in
theorem issued_pivot (u : Lane.rangeHit R₀ (W₁ i₀)) : atPivot i₀ := by
  have e := rate_at g set l price i₀
  exact ⟨u.1.trans_eq e,e.symm.trans_le u.2⟩

include base idle l tone_binary tint price in
theorem pivot_range (u : ∀ i, Shadow.Shows z.hubs (Drain.before R p h) s i.val (d i) (X i))
    (m : (R₀).2.1 (W₁ i₀) ≠ 0) : Lane.rangeHit R₀ (W₁ i₀) := by
  have e : Shadow.correction X Rev₀ (pos i₀) ≠ 0 :=
    fun q => m ((pivot_value g set l tone_binary tint price base idle).trans q)
  have y := Shadow.interval u _ e
  have h := cost_at g set l price i₀
  exact ⟨y.1.trans_eq h.symm,h.trans_le y.2⟩

end TF
end NR15.Flag.Ordered
