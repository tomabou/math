import NR15.Flag.OrderedProbe

/-! Replace each output by an arbitrary leading representative
modulo the previous outputs. Labels of the original solver remain
correct throughout the replacement. -/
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

open Submodule
local notation "E" => grove R k
local notation "f₀" => trial z k
local notation "L₀" => Wedge.extend (F:=F) M
local notation "J₀" => z.L₀.comp (Wedge.extend (F:=F) M)
local notation "K₀" => Wedge.Form.table (contact z) M

def Adapt (w : NR15.Root.Flag.Sequence I F) (t : Fin w.length → I → F) :=
  ∀ i, Leads (priorSpan w i) (emitted w i) (t i)

variable {t : Fin w.length → I → F} (ad : Adapt w t)
  (normal : NR15.Root.Flag.Normal ((contact z).table M) S univ (trial z k ∘ M) ρ w)
  (size : w.length + 1 = Fintype.card I)
  {χ π : I → ℤ} {u c : Fin w.length → ℤ}
  (color : ∀ i, solid s (χ i) (M i))
  (rate : ∀ i, solid (Drain.before R p h) (π i) (M i))
  (tint : ∀ i, solid χ (u i) (t i))
  (fee : ∀ i, solid π (c i) (t i))

def adjustedLedger (z : Layer R p s h P) (k : H) (M : I → Fin N → F)
    (w : NR15.Root.Flag.Sequence I F) (t : Fin w.length → I → F) (u c : Fin w.length → ℤ)
    (ls : Fin w.length → Finset L) : Ledger F N L where
  n := w.length
  column := z.L₀.comp (Wedge.extend M) ∘ t
  marks := ls
  tint := u
  price := fun i => c i - (h (R.hub k)).1

local notation "Parent" => Recover.restore z.split q z.boss P k

include saved odd forgetful snd m old acct child a₀ paid normal size ad colored in
theorem adjusted_box :
    ∃ src : Fin w.length → ∀ i,Y i,
      (∀ i, pins S tip (select seed (src i)) = (w.get i).2) ∧
      Box Parent (R.hub k) none (extra 0 (J₀ ∘ t))
        (extra ∅ (sum groups ∘ src)) (place w.length) := by
  have a := stars saved odd forgetful snd m child a₀
  obtain ⟨_,e⟩ := marker odd forgetful child a₀
  have b := saturation saved odd forgetful snd m old child a₀ colored
  have h := every a b e normal size (atlas_injective odd forgetful child a₀ colored)
  obtain ⟨src,g,u₀⟩ := lifted child a₀ paid a normal
  have sub : Children z k ⊆ z.boss ⁻¹' T := by
    intro i u
    change z.boss i ∈ T
    exact (show z.boss i = k from u).symm ▸ m
  let pivot : ↥(Children z k) := ⟨z.hubs.ofAxis (R.hub k),
    (z.belongs _).trans (R.own k)⟩
  have st := step saved odd forgetful snd m
  have y := tabulate child pivot st z.L₀ (shear_injective z)
    (A:=contact z) (d:=trial z k) (read_eq z k)
  have z₁ : Switch F (cols L₀ w) (L₀ ∘ t ∘ Subtype.val) (rank L₀ w) :=
    fun i => (scales (atlas_injective odd forgetful child a₀ colored) i _ _).mpr (ad i.val)
  have z₂ := bind child old acct sub st y (u₀.replace z₁)
  refine ⟨src ∘ sequence h,fun i => g (sequence h i),?_⟩
  have tag : sum groups ∘ extra seed src = extra ∅ (sum groups ∘ src) := by
    funext j
    cases j with
    | none => exact (all_blank child seed).mpr rfl
    | some => rfl
  rw [tag] at z₂
  exact ledger (f:=J₀ ∘ t) h z₂

include saved odd forgetful snd m old acct child a₀ paid normal size ad colored color rate tint fee in
theorem adjusted :
    ∃ src : Fin w.length → ∀ i,Y i,
      (∀ i, pins S tip (select seed (src i)) = (w.get i).2) ∧
      (adjustedLedger z k M w t u c (sum groups ∘ src)).Valid Parent (R.hub k) p s := by
  obtain ⟨src,g,b⟩ := adjusted_box saved odd forgetful snd m old acct child a₀ paid colored ad normal size
  refine ⟨src,g,b,fun i => (lift_solid color (tint i)).through (shear_solid z),?_⟩
  intro i
  have t₁ : L₀ (t i) ∈ zone F E := by
    rw [← atlas_range odd forgetful child a₀]
    exact ⟨_,rfl⟩
  have y : J₀ (t i) ∈ zone F E := shear_in z t₁
  exact price_rise saved ((lift_solid rate (fee i)).through (price_shear z))
    (zone_iff.mp y) (b.free (some i))

end TF
end NR15.Flag.Ordered

