import NR15.Flag.LaneVisible
import NR15.Flag.OrderedIssued

/-! A physical mark crossing a numerical stage supplies the
ordered and price witnesses for every assembled task. -/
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

local notation "α₁" => Drain.before R p h (R.hub k)
local notation "β₁" => Drain.before R p h (z.hubs.hub b.val)
local notation "R₀" => issued Z₀ α₁ β₁ upper₀ a₀
variable {j₀ L₀ k₁ : ℕ}

variable {ls₀ : Fin r.seq.length → Finset L}
    (tr₀ : Transfer d b q own (revised g set l tone_binary tint price) ls₀ (locus g set))
    {B : Finset L} {t : ℤ}
  (marked : markedOn own B b.val)
  (active : Drain.active R h k)
  (unique : Subsingleton (Leg q z.hubs.hub b.val (partID own B b.val)))
  (x : Leg (Recover.restore z.split q z.boss P) R.hub k B)
  (y : Leg q z.hubs.hub b.val (partID own B b.val))
local notation "depth" => ((Prod.fst (h (R.hub k)) : ℕ) : ℤ)
local notation "cost" => Finset.card (marks (Children z k) own B (Subtype.val b))
local notation "low" => spot (R:=z.hubs) (Drain.before R p h) t (d b) (index d b i₀) y
local notation "Result₀" => adjustedLedger z k (coords d) r.seq (Revision.cols Rev₀) r.tint r.price ls₀
local notation "top₀" => spot (R:=R) p (t+depth) Result₀ (pos i₀) x


include saved odd forgetful snd m old acct good tr₀ marked active unique in
theorem visible : Lane.Visible R₀ (W₁ i₀) low top₀ cost := by
  constructor
  · intro L p _ q
    exact follows tr₀ marked unique x y C₀ (term g set l) (amount g set l) p
      (fun u => issued_order g set l price (q u))
  · intro j _ q
    exact pay_price saved odd forgetful snd m old acct good tr₀ marked active unique x y C₀
      (fun u => issued_price g set l price (q u))
  intro _ q
  exact pay_pivot saved odd forgetful snd m old acct good tr₀ marked active unique x y
    (fun u => issued_pivot g set l price (q u))

end TF
end NR15.Flag.Ordered
