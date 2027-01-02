import NR15.Flag.RosterPress
import NR15.Flag.OrderedBoard
import NR15.Flag.OrderedClipped

/-! Physical validity of the updated principal. In this order of
operations each arm adds a small-circuit term (when present), then
subtracts the trimmed physical pivot. -/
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


include l in
theorem principal (i₀ : Wing d b) :
    Roster.row Z₀ (W₁ i₀) = (pos i₀).val := by
  change Wires.unit σ.2.1 (σ.1.2 (W₁ i₀)) = _
  rw [l.names]
  rfl

include l price in
theorem cost_at (i₀ : Wing d b) :
    Roster.rate Z₀ (W₁ i₀) = r.price (pos i₀) := by
  rw [Roster.rate,principal g set l,price]
  rfl

include base idle in
theorem pivot_value :
    Roster.pivot (Z₀,upper₀,a₀) (W₁ i₀) =
      Shadow.correction X Rev₀ (pos i₀) := by
  have t := l.plain_value g (m:=a₀) (y₀:=Shadow.source d X) idle (base _) (fun i _ => base i)
  rw [Roster.read (x:=(Z₀,upper₀,a₀)) (l.inside i₀),Shadow.compute_correction]
  dsimp only
  rw [cost_at g set l price]
  split
  · exact t
  rfl

variable {V : Type} [AddCommGroup V] [Module F V] {φ : Dual F V}
    {E : (Fin N → F) →ₗ[F] V} {M : Mem F} {k₀ : ℕ}
    (before : M (e (pole d b i₀)) = φ (E (Shadow.live d X (pole d b i₀))))
    (pivot : M k₀ = φ (E (axis F (R.hub k))))
local notation "next₀" => φ ((E.comp (Shadow.back z)) (Shadow.grow X Rev₀ (pos i₀)))
local notation "chip" => Roster.pivot (Z₀,upper₀,a₀) (W₁ i₀) * M k₀

include base idle before pivot in
theorem all_rows (row : ∀ j ∈ Wires.inScope e H₀ σ.2.1, M (e j) = φ (E (Shadow.live d X j))) :
    Roster.update Z₀ (W₁ i₀) M (Wires.evaluate (Wires.plain σ.2.1).1 M) - chip = next₀ := by
  rw [Shadow.compute,l.plain_value g (y₀:=φ ∘ E ∘ Shadow.live d X) idle before row,
    pivot_value g set l tone_binary tint price base idle,pivot]
  rfl

include base idle before pivot in
theorem dark_rows
    (row : ∀ j ∈ Wires.inScope e H₀ σ.2.1 ∩ {i | charcoal d i = true},
      M (e j) = φ (E (Shadow.live d X j)))
    (u : charcoal d (pole d b i₀) = true) :
    Roster.update Z₀ (W₁ i₀) M (Wires.evaluate (Wires.dense σ.2.1).1 M) - chip = next₀ := by
  rw [Shadow.compute,l.dark_value g (y₀:=φ ∘ E ∘ Shadow.live d X) idle before row u,
    pivot_value g set l tone_binary tint price base idle,pivot]
  rfl

end TF
end NR15.Flag.Ordered
