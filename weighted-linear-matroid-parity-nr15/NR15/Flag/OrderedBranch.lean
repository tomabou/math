import NR15.Flag.OrderedLegs

/-! Combined local result for a heavy child. All principal arms
except a controlled number per grade can be represented by one
or two old arms, before applying the new flag shear. -/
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

local notation "Trial" => sheet (contact z) (trial z k) z.hubs.hub seed v
local notation "Good" => fun l paint => ordinary l B₁ s E paint

include saved odd forgetful snd m old acct child in
theorem assemble {B : Type} [Fintype B] [DecidableEq B]
    {src : B → ∀ i,Y i} {u : B → Fin N → F} {priority : B → ℕ}
    (tr : Trace F (Slots.Weak r) Trial src u priority) :
    Box (Recover.restore z.split q z.boss P k) (R.hub k) none
      (extra 0 (z.L₀ ∘ u))
      (sum groups ∘ extra seed src) (aboveRank priority) := by
  have sub : Children z k ⊆ z.boss ⁻¹' T := by
    intro i u
    change z.boss i ∈ T
    exact (show z.boss i = k from u).symm ▸ m
  let pivot : ↥(Children z k) := ⟨z.hubs.ofAxis (R.hub k),
    (z.belongs _).trans (R.own k)⟩
  have st := step saved odd forgetful snd m
  have a := tabulate child pivot st z.L₀ (shear_injective z)
    (A:=contact z) (d:=trial z k) (read_eq z k)
  exact bind child old acct sub st a tr

include saved odd forgetful snd m old acct child a₀ paid colored member diff heads prior normal in
theorem heavy_child :
    ∃ (src : Z → ∀ i,Y i) (pos : J → Z) (l : LegsB) (paint : J → ℤ)
      (u : J → Fin N → F),
      (∀ i, pins S tip (select seed (src i)) = (w.get i.val).2) ∧
      Certified l s E G paint ∧
      (∀ i, Good l paint i →
        Simple l B₁ (zone F (shaded E s (paint i))) i (u i)) ∧
      (∀ i j, B₁ i < B₁ j → R₁ (pos j) < R₁ (pos i)) ∧
      (∀ r, #((shaded_rows (shorten X pos (Good l paint) u) (shaded E s r)).filter
        (fun q => ¬ marked pos (Good l paint) q)) ≤ 3 * count (shaded (E \ G) s r)) ∧
      Box (Recover.restore z.split q z.boss P k) (R.hub k) none
        (extra 0 (z.L₀ ∘ shorten X pos (Good l paint) u))
        (sum groups ∘ extra seed src) (aboveRank R₁) := by

  obtain ⟨l,paint,c,g⟩ := legs saved odd forgetful snd m old child colored member diff
  have p := stars saved odd forgetful snd m child a₀
  obtain ⟨src,e,t⟩ := lifted child a₀ paid p normal
  obtain ⟨pos,a,f⟩ := focus child a₀ paid c p normal e t g heads prior
  obtain ⟨u,r'⟩ := g.columns B₁
  have inj : Function.Injective B₁ := reverse_inj (big_order child b)
  exact ⟨src,pos,l,paint,u,e,g,r',fun _ _ n => f.sorted n,
    f.excess g inj r',assemble saved odd forgetful snd m old acct child (f.keep r')⟩

end TF
end NR15.Flag.Ordered

