import NR15.Flag.OrderedVisit

/-! One LF transition, expressed entirely in the strict prefixes
of the real catalogs. -/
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

open Pf.Tag.Setting NR15.Root
namespace TF

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq F] [Fintype L]
  {Y : ↥(Children z k) → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {S : I → I} {seed : ∀ i,Y i} {tip : All seed → I} {M : I → Fin N → F}
  {ρ : I → ℕ} {w : NR15.Root.Flag.Sequence I F}
  {groups : ∀ i,Y i → Finset L} {r : ∀ i,Y i → ℕ} {v : ∀ i,Y i → Fin N → F}
  {pay : L → ℤ} {own : z.Tops → Set L}
  (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
  (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
  (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
  (acct : Account q (z.boss ⁻¹' T) pay own)
  (child : ∀ i, Box (q i.val) (z.hubs.hub i.val) (seed i) (v i) (groups i) (r i))
  (a₀ : Atlas (owner seed) S tip z.hubs.hub (vector seed v) M)
  (paid : ∀ i, ρ (tip i) = priority seed r i)

variable {b : ↥(Children z k)} {j : Fin N}
  (colored : ∀ i a, a ≠ seed i → mono s (v i a))
  (member : j ∈ stems z b.val) (diff : j ≠ R.hub k)
  {heavy : I → Prop}
  (heads : ∀ i, heavy (tip (big seed b i)))
  (prior : Priority ((contact z).table M) S (trial z k ∘ M) ρ w heavy)
  (normal : NR15.Root.Flag.Normal ((contact z).table M) S univ (trial z k ∘ M) ρ w)
local notation "J" => Pick seed b
local notation "LegsB" => Legs (contact z) (trial z k) (z.hubs.hub b.val)
  (lights seed b) z.hubs.hub (wings seed v b) (cores seed v b)
local notation "Z" => Index (Wedge.extend M) w
local notation "X" => cols (Wedge.extend M) w
local notation "R₁" => rank (Wedge.extend M) w
local notation "B₁" => position seed r b
local notation "E" => grove R k
local notation "G" => stems z b.val

variable {src : Index (Wedge.extend M) w → ∀ i, Y i}
  {pos : Pick seed b → Index (Wedge.extend M) w} {ss : Pick seed b → SideChoice seed b}
  {l : Legs (contact z) (trial z k) (z.hubs.hub b.val) (lights seed b)
    z.hubs.hub (wings seed v b) (cores seed v b)}
  (f : Focused l (position seed r b) (sheet (contact z) (trial z k) z.hubs.hub seed v)
    (slot seed b) (Slots.Weak r) src (cols (Wedge.extend M) w)
    (rank (Wedge.extend M) w) pos ss)
  {hit : Prop} {width : ℕ} {B : Finset L}

variable (priced : ∀ i a, a ≠ seed i → mono (Drain.before R p h) (v i a))
    (c : Coordinate l) {paint : Pick seed b → ℤ}
    (g : Certified l (Drain.before R p h) (grove R k) (stems z b.val) paint)
local notation "P₀" => Drain.before R p h
local notation "α₀" => Drain.before R p h (R.hub k)
local notation "β₀" => Drain.before R p h (z.hubs.hub b.val)
local notation "Trial" => sheet (contact z) (trial z k) z.hubs.hub seed v

include saved odd forgetful snd m old acct child member diff f a₀ colored priced c g in
theorem hit_transfer (i : J) (marked : markedOn own B b.val)
    (enc : hit → Visit ((contact z).table M) S (trial z k ∘ M) w
  (tip ∘ big seed b) B₁ (Subtype.val ∘ pos) paint α₀ β₀ i width)
    (x : Leg (Recover.restore z.split q z.boss P) R.hub k B) :
    ∃ y : Leg q z.hubs.hub b.val (partID own B b.val),
      Advance width (marks (Children z k) own B b.val).card hit
        (Leg.earlier (high F (v b) (r b) i.val) y)
        (Leg.earlier (high F (extra 0 (z.L₀ ∘ X)) (aboveRank R₁) (some (pos i))) x) := by
  rw [← incoming child f,← outgoing f z.L₀]
  exact Pf.Tag.Setting.single_step saved odd forgetful snd m old acct (deck child)
    (Ordered.split seed b) b.prop member.1 diff member.2 marked (f.head i)
    (fun t => valid_visit saved odd forgetful snd m child a₀ colored f priced c g i (enc t)) x

end TF
end NR15.Flag.Ordered

