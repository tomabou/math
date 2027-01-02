import NR15.Flag.OrderedPhysical
import NR15.Flag.OrderedFrame

/-! End-to-end single layer result. The TF interface uses only
the exact coordinates, a list of linear output forms, and their
labels. All other structural hypotheses come from the panel itself. -/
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
abbrev Children (z : Layer R p s h P) (k : H) := {i | z.boss i = k}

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

include saved odd forgetful snd m child a₀ in
theorem stars : DNS.Spine.Stars ((contact z).table M) S :=
  field odd forgetful (deck child) (step saved odd forgetful snd m) a₀

include saved odd forgetful snd m old acct child a₀ paid in
theorem plug (normal : NR15.Root.Flag.Normal ((contact z).table M) S univ
    (trial z k ∘ M) ρ w) :
    ∃ src : Index (Wedge.extend M) w → ∀ i,Y i,
      (∀ i, pins S tip (select seed (src i)) = (w.get i.val).2) ∧
      Box (Recover.restore z.split q z.boss P k) (R.hub k) none
        (extra 0 (z.L₀ ∘ cols (Wedge.extend M) w))
        (sum groups ∘ extra seed src) (aboveRank (rank (Wedge.extend M) w)) := by
  have p := stars saved odd forgetful snd m child a₀
  obtain ⟨src,e,t⟩ := lifted child a₀ paid p normal
  have sub : Children z k ⊆ z.boss ⁻¹' T := by
    intro i u
    change z.boss i ∈ T
    exact (show z.boss i = k from u).symm ▸ m
  let pivot : ↥(Children z k) := ⟨z.hubs.ofAxis (R.hub k),
    (z.belongs _).trans (R.own k)⟩
  have st := step saved odd forgetful snd m
  have a := tabulate child pivot st z.L₀ (shear_injective z)
    (A:=contact z) (d:=trial z k) (read_eq z k)
  exact ⟨src,e,bind child old acct sub st a t⟩

end TF
end NR15.Flag.Ordered
