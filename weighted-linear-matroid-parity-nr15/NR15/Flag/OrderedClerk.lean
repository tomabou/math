import NR15.Flag.OrderedLayout
import NR15.Flag.OrderedClose

/-! Physical hypotheses for the flat solver, and full validation at
the uncompressed array boundary. -/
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
variable {u n : ℕ} {a b : ℤ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

namespace TF
variable [Fintype L] [DecidableEq F]
  (d : ↥(Children z k) → Ledger F N L)

def input := Wedge.Form.table (contact z) (coords d)
def start := trial z k ∘ coords d

structure Work : Prop where
  stars : DNS.Spine.Stars (input d) (post d)
  full : NR15.Root.Flag.Filled (input d) (post d) univ (start d)
  endpt : ∃ y, NR15.Root.Flag.End univ (start d) y
  saturated : NR15.Root.Flag.Saturated (input d) (post d) (start d)
  color : Dye (input d) (start d) (tones d) (s (R.hub k))
  value : Dye (input d) (start d) (wages d) ((Drain.before R p h) (R.hub k))

structure Report where
  seq : NR15.Root.Flag.Sequence (Cells d) F
  tint : Fin seq.length → ℤ
  price : Fin seq.length → ℤ
  normal : NR15.Root.Flag.Normal (input d) (post d) univ (start d) (order d) seq
  length : seq.length + 1 = Fintype.card (Cells d)
  hue : ∀ i, solid (tones d) (tint i) (emitted seq i)
  fee : ∀ i, solid (wages d) (price i) (emitted seq i)

variable {d} (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
  (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
  {own : z.Tops → Set L}
  (saved : Loaded R s p h P)
  (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
  (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
  (acct : Account q (z.boss ⁻¹' T) pay own)

include saved good odd forgetful snd m old in
theorem work : Work d := by
  have a := atlas good odd forgetful
  have c := boxes good
  have u := colored good
  exact ⟨stars saved odd forgetful snd m c a,
    filled saved odd forgetful snd m old c a u,marker odd forgetful c a,
    saturation saved odd forgetful snd m old c a u,
    dye (contact_compatible z) (trial_priced z k) (colors good),
    dye (price_contact z) (price_trial z k) (rates good)⟩

include saved good odd forgetful snd m old acct in
theorem receive (r : Report d) :
    ∃ src : Fin r.seq.length → ∀ i, (d i).Slot,
      (∀ i, pins (post d) (address d) (select (unit d) (src i)) = (r.seq.get i).2) ∧
      (recordLedger z k (coords d) r.seq r.tint r.price (sum (named d) ∘ src)).Valid
        (Recover.restore z.split q z.boss P k) (R.hub k) p s :=
  recorded saved odd forgetful snd m old acct (boxes good) (atlas good odd forgetful)
    costed (colored good) r.normal r.length (colors good) (rates good) r.hue r.fee

end TF
end NR15.Flag.Ordered
