import NR15.Flag.OrderedInterior

/-! The three types of traversal, including a non-hit. The choice
of future label is unrestricted and the relevant prices are the
local prices of the incoming heavy legs. -/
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


def Visit {J₀ : Type} (K : Matrix I I F) (h : I → I) (d : I → F)
    (w : NR15.Root.Flag.Sequence I F) (tip : J₀ → I) (ord : J₀ → ℕ)
    (u : J₀ → Fin w.length) (price : J₀ → ℤ) (r t : ℤ) (i : J₀) (width : ℕ) :=
  Nonempty (Cross K h d w tip ord u i width) ∨
    (width = 1 ∧ ∃ j k, ord j ≤ ord i ∧ ord i ≤ ord k ∧
      Interior K h d w tip u j ∧ price j ≠ r ∧ price j ≠ t ∧
      Interior K h d w tip u k ∧ price k ≠ r ∧ price k ≠ t)

include saved odd forgetful snd m child a₀ colored priced c g f in
theorem valid_visit (i : J) (u : Visit ((contact z).table M) S (trial z k ∘ M) w
  (tip ∘ big seed b) B₁ (Subtype.val ∘ pos) paint α₀ β₀ i width) :
    (f.head i).Valid width := by
  rcases u with ⟨r⟩|⟨rfl,j,k,a,t,d,e,p,x,y,r⟩
  · left
    have st := stars saved odd forgetful snd m child a₀
    obtain ⟨t⟩ := r
    exact t.encloses child a₀ c st f (atlas_injective odd forgetful child a₀ colored)
  have h₁ := interior saved odd forgetful snd m child a₀ colored f priced c g j d e p
  have h₂ := interior saved odd forgetful snd m child a₀ colored f priced c g k x y r
  exact f.bridge (reverse_inj (big_order child b)) h₁ h₂ a t

end TF
end NR15.Flag.Ordered

