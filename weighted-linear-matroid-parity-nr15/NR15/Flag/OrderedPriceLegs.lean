import NR15.Flag.OrderedActual
import NR15.Flag.OrderedInstall
import NR15.Flag.OrderedMiddle

/-! Reading a heavy arm at its actual price, before stretching
the parent branch. -/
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

variable (priced : ∀ i a, a ≠ seed i → mono (Drain.before R p h) (v i a))
local notation "P₀" => Drain.before R p h
local notation "α₀" => Drain.before R p h (R.hub k)
local notation "β₀" => Drain.before R p h (z.hubs.hub b.val)
local notation "Trial" => sheet (contact z) (trial z k) z.hubs.hub seed v

include odd forgetful child colored priced saved snd m old member diff in
theorem price_legs :
    ∃ (l : LegsB) (paint : J → ℤ), Coordinate l ∧ Certified l P₀ E G paint := by
  have d := deck child
  have cut := Ordered.split seed b
  have u (x : All seed) : mono s (vector seed v x) :=
    colored x.1 _ x.2.prop
  have a (x : All seed) : mono P₀ (vector seed v x) :=
    priced x.1 _ x.2.prop
  have j₀ := segment odd forgetful d cut b.prop u (big_indep child b)
  have h₀ : Segment (lights seed b) z.hubs.hub (wings seed v b)
      (z.hubs.hub b.val) (cores seed v b) P₀ E G :=
    ⟨j₀.inside,j₀.plain,j₀.pivot,j₀.wing,j₀.left,fun i => a (small seed b i),fun i => a (big seed b i),j₀.free⟩
  obtain ⟨l,c,t⟩ := h₀.coordinates (price_trial z k) (price_contact z)
  choose paint grad using h₀.colors
  exact ⟨l,paint,c,h₀,loaded odd forgetful d cut b.prop,grad,
    mounted saved odd forgetful snd m old d cut b.prop member.1 diff member.2,t⟩

include priced in
theorem trials (x : ∀ i,Y i) : mono P₀ (Trial x) :=
  grade (o:=owner seed) (v:=vector seed v) (stem:=z.hubs.hub)
    (fun i => priced i.1 _ i.2.prop) (select seed x) (price_trial z k) (price_contact z)

end TF
end NR15.Flag.Ordered

