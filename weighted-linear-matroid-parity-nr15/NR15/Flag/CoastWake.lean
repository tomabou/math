import NR15.Flag.CoastRoot
import NR15.Flag.QuayMask
/-! A root portion in the public calendar is the piece used
by the physical equality criterion. -/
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


open scoped symmDiff
open NR15.Flag.Pf.Tag.Setting

variable {B : Selection p} {X : Selection r} (t : Registered q c Q)
    (v : Tight A w L J S (J ∆ B) X)


open NR53.Phys.Bands Retire

variable {Y : Publication F n (Fin p)}
    (seen : ∀ i, Y 0 i = Q (R.ofAxis i))

local notation "world₀" => (Branched.start z 0)
local notation "lab₀" => (Sum.inl : Fin p → Ordinary.Name p S)
include q c
theorem pieceAt (i : Pillar R f) :
    piece (Tags.position q c) i B = portion world₀ τ lab₀ B 0 (R.hub i.val) := by
  ext l
  rw [mem_piece,portion,mem_filter]
  apply and_congr_right
  intro _
  rw [← (Slice.start c.stack).cell (R.own i.val) (Nat.zero_le _)]
  exact ⟨fun w => congrArg Subtype.val w,fun w => Subtype.ext w⟩

include t v unique seen
theorem awake (i : Fin n)
    (h : (portion world₀ τ lab₀ B 0 i).Nonempty) :
    Nonempty (Witness Y world₀ τ lab₀ B 0 i) := by
  obtain ⟨l,m⟩ := h
  have w := (mem_filter.mp m).2
  have u : i = R.hub (Tags.position q c l).val :=
    Fin.ext (w.2.symm.trans ((Slice.start c.stack).pin _ w.1))
  rw [u] at m ⊢
  have e := pieceAt (B:=B) q c (Tags.position q c l)
  obtain ⟨L₀⟩ := root_leg q c unique t v _ ⟨l,e.symm ▸ m⟩
  exact ⟨publish L₀ (by rw [seen,R.own]) e⟩

end NR15.Flag.Ordered

