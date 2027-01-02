import NR15.Flag.OrderedInactive
import NR15.Flag.OrderedRoot
import NR15.Root.Port

/-! The same physical labels at the root serve all supports of the
pending problem. Each selected root arm will eventually be decoded by
following just its child witnesses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags NR15.Tier.Tree
open NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {Q : H → Tagged F (Fin n) (Fin p)}
  [DecidableEq H] [Fintype (Pillar R f)]
  (q : Source A w J S τ C s z)
  (c : Branched.Chart A w J S L z R P f m g)
  (unique : NoNeutral A w L J S)

def Registered (_q : Source A w J S τ C s z)
    (_c : Branched.Chart A w J S L z R P f m g)
    (Q : H → Tagged F (Fin n) (Fin p)) :=
  Calendar C τ (Sum.inl : Fin p → Ordinary.Name p S) (pairFee J w)
    (Front.paint n (Branched.start z 0).1.1) R (evalAt n z.1.1.2)
    (fun i => z.2 i.val) P (others R f) Q

include q c in
theorem register : ∃ Q, Registered q c Q := calendar (q.raw c)

variable (t : Registered q c Q)

include t unique in
theorem safe_root : Safe Q (others R f) := by
  obtain ⟨x,_⟩ := Calendar.labels t
  rintro i hi K ne _ ⟨a,b,u,v⟩
  exact Tags.nonempty q c x unique (i:=⟨i,hi⟩) ne v

include t unique in
theorem deploy_calendar :
    ∃ raw, Deployed q c raw ∧ Canonical Q P (Tags.position q c) raw := by
  obtain ⟨a,d⟩ := Calendar.labels t
  have all (i : Pillar R f) (K : Selection p) (v : ∀ j ∈ K, Tags.position q c j = i) :
      ∃ y, Value Q i.val K y := by
    obtain ⟨w,x,b,y,u⟩ := a.all i.val i.property K fun _ e => congrArg Subtype.val (v _ e)
    exact ⟨y,w,b,x,u⟩
  obtain ⟨raw,v⟩ := canonical (c.stack.saved.shape paint_odd) d a.forgetful all a.account
  exact ⟨raw,⟨Tags.pure q c a v unique,evaluation q c a v.local_on,Q,a,d,v⟩,v⟩

namespace Row
variable (d : Pillar R f → Ledger F n (Fin p))
abbrev Slot (i : Pillar R f) := (d i).Slot
def blank (i : Pillar R f) : Slot d i := none
def column (i : Pillar R f) := (d i).slides
def group (i : Pillar R f) := (d i).issues
def order (i : Pillar R f) := place (d i).n

def Valid (Q : H → Tagged F (Fin n) (Fin p)) (z : Depot F) :=
  ∀ i, (d i).Valid (Q i.val) (R.hub i.val) (evalAt n z.1.1.2)
    (Front.paint n (Branched.start z 0).1.1)

variable {d} (h₀ : Valid d Q z)

include t unique h₀ in
theorem dictionary : ∃ raw, Deployed q c raw ∧
    Candidates (Tags.position q c) raw (blank d) (column d) (group d) (order d) := by
  obtain ⟨raw,v,u⟩ := deploy_calendar q c unique t
  exact ⟨raw,v,candidates u (Calendar.labels t).1.account (fun i => (h₀ i).pack)⟩

end Row
end NR15.Flag.Ordered
