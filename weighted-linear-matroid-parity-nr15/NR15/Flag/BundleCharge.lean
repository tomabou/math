import NR15.Flag.BundleFlow

/-! A complete per-stage allowance, including all newly acquired names. -/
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


variable {n : ℕ} {u : Bool} {M : Mem F} {φ : Dual F (Fin N → F)}
    (bi : Function.Injective e) (lim : ∀ i, e i < n)
    (all : ∀ i ∈ H₀, ∃ j, pole d b j = i)
    (reads : ∀ i, u = false ∨ charcoal d i = true →
      M (e i) = Direct.erase (R.hub k) φ (coords d i))
local notation "Rev₀" => revised g set l tone_binary tint price
local notation "Q₀" => adjustedLedger z k (coords d) r.seq (Revision.cols (Rev₀)) r.tint r.price ls
local notation "job₀" => Bundle.delivery σ n (Prod.fst (h (R.hub k)))
local notation "X₀" => Bundle.issued (job₀)
local notation "st₀" => Bundle.stage (job₀) u

open Bundle
variable {x : Packet} {i₀ j₀ : ℕ} {v₀ : Wing d b}
    (pr : Stores (d b) x) (src : x.1 = σ.1)

variable {Z : ℕ} (billed : NR15.Root.TF.Reply (input d) (post d) (start d) (order d)
    H₀ e (charcoal d) (wages d) a r.seq v σ.2 Z)
local notation "D₀" => Linked.tickets (charcoal d) H₀ u

include l lim all billed in
theorem charge : Charge (X₀) u n (st₀) (((D₀)+1) * (Z+6)) := by
  have q : 5*((D₀)+1) ≤ ((D₀)+1) * (Z+6) := by rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_,(l.switch_count billed.valid (d:=u) (n:=n)).trans ((Nat.mul_le_mul_left _ (by omega : 2 ≤ Z+6))),?_⟩
  · have k : fresh (X₀) u n ⊆ (Linked.sublist e H₀ σ.2.1 u).image (n+·) := by
      intro i a
      obtain ⟨t,h⟩ := mem_filter.mp a
      obtain ⟨j,w,c,rfl⟩ := mem_pool.mp t
      obtain ⟨v,r⟩ := l.upper billed.valid lim all ⟨j,w.trans_eq billed.valid.correct.size⟩ h
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨v,c⟩,r.symm⟩
    exact ((card_le_card k).trans card_image_le).trans ((l.fresh_scaled all billed).trans q)
  push_cast
  exact l.fee_scaled all billed

end TF
end NR15.Flag.Ordered

