import NR15.Flag.OrderedPositions

/-! A numerical list of physical trial forms closes the layer,
producing a ledger with the displayed array order and actual grades.
The source tuple per form is unique. -/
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

variable (normal : NR15.Root.Flag.Normal ((contact z).table M) S univ (trial z k ∘ M) ρ w)
  (size : w.length + 1 = Fintype.card I)
  {χ π : I → ℤ} {u c : Fin w.length → ℤ}
  (color : ∀ i, solid s (χ i) (M i))
  (rate : ∀ i, solid (Drain.before R p h) (π i) (M i))
  (tint : ∀ i, solid χ (u i) (emitted w i))
  (fee : ∀ i, solid π (c i) (emitted w i))

def recordLedger (z : Layer R p s h P) (k : H) (M : I → Fin N → F)
    (w : NR15.Root.Flag.Sequence I F) (u c : Fin w.length → ℤ)
    (ls : Fin w.length → Finset L) : Ledger F N L where
  n := w.length
  column := z.L₀.comp (Wedge.extend M) ∘ emitted w
  marks := ls
  tint := u
  price := fun i => c i - (h (R.hub k)).1

local notation "Parent" => Recover.restore z.split q z.boss P k

include saved odd forgetful snd m old acct child a₀ paid normal size colored in
theorem record_box :
    ∃ src : Fin w.length → ∀ i,Y i,
      (∀ i, pins S tip (select seed (src i)) = (w.get i).2) ∧
      Box Parent (R.hub k) none (extra 0 (J₀ ∘ emitted w))
        (extra ∅ (sum groups ∘ src)) (place w.length) := by
  have a := stars saved odd forgetful snd m child a₀
  obtain ⟨_,e⟩ := marker odd forgetful child a₀
  have b := saturation saved odd forgetful snd m old child a₀ colored
  have h := every a b e normal size (atlas_injective odd forgetful child a₀ colored)
  obtain ⟨src,g,t⟩ := plug saved odd forgetful snd m old acct child a₀ paid normal
  refine ⟨src ∘ sequence h,fun i => g (sequence h i),?_⟩
  have tag : sum groups ∘ extra seed src = extra ∅ (sum groups ∘ src) := by
    funext j
    cases j with
    | none => exact (all_blank child seed).mpr rfl
    | some => rfl
  rw [tag] at t
  exact ledger (f:=J₀ ∘ emitted w) h t

include saved odd forgetful snd m old acct child a₀ paid normal size colored color rate tint fee in
theorem recorded :
    ∃ src : Fin w.length → ∀ i,Y i,
      (∀ i, pins S tip (select seed (src i)) = (w.get i).2) ∧
      (recordLedger z k M w u c (sum groups ∘ src)).Valid Parent (R.hub k) p s := by
  obtain ⟨src,g,b⟩ := record_box saved odd forgetful snd m old acct child a₀ paid colored normal size
  refine ⟨src,g,b,fun i => (lift_solid color (tint i)).through (shear_solid z),?_⟩
  intro i
  have t : L₀ (emitted w i) ∈ zone F E := by
    rw [← atlas_range odd forgetful child a₀]
    exact ⟨_,rfl⟩
  have y : J₀ (emitted w i) ∈ zone F E := shear_in z t
  exact price_rise saved ((lift_solid rate (fee i)).through (price_shear z))
    (zone_iff.mp y) (b.free (some i))

end TF
end NR15.Flag.Ordered
