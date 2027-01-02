import NR15.Flag.OrderedRatedUpper
import NR15.Flag.OrderedRatedFinish
import NR15.Flag.OrderedRatedBridge

/-! Strengthen the adjusted local flag. The chosen proof labels are
still exactly those returned by the original solver, even after all
supported triangular changes. -/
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


variable {t : Fin w.length → I → F} (ad : Adapt w t)
  (normal : NR15.Root.Flag.Normal ((contact z).table M) S univ (trial z k ∘ M) ρ w)
  (size : w.length + 1 = Fintype.card I)
  {π : ↥(Children z k) → ℕ} {ι : I → ℕ}
  (valid : ∀ i, Ranked F (applyAt (q i.val)) (code (z.hubs.hub i.val) (seed i) (v i))
    (groups i) (r i))
  (pi : Function.Injective π) (axis_id : ∀ i, ι (tip i) = π i.1)
  (hub : ∀ i, ι (S (tip i)) = π i.1)
  (lex : NR15.Root.Flag.Highest S ρ ι (NR15.Root.Flag.Realizes ((contact z).table M) S univ (trial z k ∘ M)) w)
local notation "Parent" => Recover.restore z.split q z.boss P k

include saved odd forgetful snd m old acct child a₀ paid normal size ad colored valid pi axis_id hub lex
theorem adjusted_ranked {src : Fin w.length → ∀ i,Y i}
    (g : ∀ i, pins S tip (select seed (src i)) = (w.get i).2) :
    Ranked F (applyAt Parent) (code (R.hub k) none (extra 0 (J₀ ∘ t)))
      (extra ∅ (sum groups ∘ src)) (place w.length) := by
  have a := stars saved odd forgetful snd m child a₀
  obtain ⟨_,e⟩ := marker odd forgetful child a₀
  have b := saturation saved odd forgetful snd m old child a₀ colored
  have h := every a b e normal size (atlas_injective odd forgetful child a₀ colored)
  have u₀ := ranked_trace child a₀ paid pi axis_id hub a lex g
  have z₂ := rated_upper saved odd forgetful snd m old acct child a₀ colored ad valid pi u₀
  exact finished (f:=J₀ ∘ t) (l:=sum groups ∘ src) h z₂

end TF
end NR15.Flag.Ordered
