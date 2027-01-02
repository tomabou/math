import NR15.Tier.Parcel
import NR15.Tier.Cell

/-! Splitting real pairs according to the physical top vertex. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Deal
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : NR53.Mat F r p} {J : Selection p}
  {S : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}

abbrev Book (F : Type) := Mem Bool × Addr × Mem ℤ × Image F

def boss (d : Book F) (i : ℕ) := d.2.2.2.1.2.1.1.1.1.1.2.1 i
def mark (d : Book F) (i : ℕ) := boss d (d.2.1.1 i)

def hand (p : ℕ) (d : Book F) (j : ℕ) : Hand F :=
  (Gather.split p (mark d) d.1 j,j,d.2)

variable (d : Book F) (j : ℕ)

def put (p : ℕ) (d : Book F) (j : ℕ) : Fin (pairs (hand p d j)) ↪ Fin p :=
  (Gather.valid p (mark d) d.1 j).embed

def link (τ : Reprice.Task (Ordinary.Name p S) n) (d : Book F) (j : ℕ) :
    Axis (hand p d j) ↪ Fin n :=
  ⟨fun t => (layout τ).leg (put p d j t.1,t.2),
    fun _ _ e => Prod.ext ((put p d j).injective (Prod.mk.inj ((layout τ).pair e)).1)
      (Prod.mk.inj ((layout τ).pair e)).2⟩

theorem linked (i : Axis (hand p d j)) :
    Recording.label τ (link τ d j i) = τ.snd (.inl (put p d j i.1)) := by
  change Recording.label τ ((layout τ).leg _) = _
  simp [Recording.label,Branched.layout,Reprice.Task.name]

theorem label_iff (i k : Axis (hand p d j)) :
    Recording.label τ (link τ d j i) = Recording.label τ (link τ d j k) ↔ i.1 = k.1 := by
  rw [linked,linked]
  constructor
  · intro e
    apply (put p d j).injective
    have t := congrArg τ.name e
    simpa using t
  exact fun e => by rw [e]

theorem addressed (a : Names (layout τ) d.2.1) (i : Axis (hand p d j)) :
    axisAt (hand p d j) (number (hand p d j) i).val = (link τ d j i).val := by
  rw [axisAt,number_eq]
  have v : (2*i.1.val+leg i.2)/2 = i.1.val := by unfold leg; split <;> omega
  rw [v]
  change (if _ then d.2.1.1 (put p d j i.1).val else
    d.2.1.2.1 (d.2.1.1 (put p d j i.1).val)) = ((layout τ).leg _).val
  rw [a.other,a.tip]
  rcases i with ⟨i,(_|_)⟩ <;> simp [leg]

structure Correct (d : Book F) (q : Branched.Source A w J S τ C s z) : Prop where
  names : Names (layout τ) d.2.1
  mask : ∀ i : Fin p, d.1 i.val = true ↔ i ∈ J
  costs : ∀ i : Fin p, d.2.2.1 i.val = w i
  file : d.2.2.2 = run (cabinet z)
  signs : ∀ i : Fin p, ∀ b, s ((layout τ).leg (i,b)) = basisSide J (i,b)

namespace Correct
variable {d : Book F} {q : Branched.Source A w J S τ C s z} (a : Correct d q)
  (c : Branched.Chart A w J S L z R P f m g)
include a

theorem side (i : Fin (pairs (hand p d j))) :
    put p d j i ∈ J ↔ i ∈ selected (hand p d j) := by
  rw [← a.mask,mem_selected]
  exact ((Gather.valid p (mark d) d.1 j).at_pos i).2.2

theorem toll (i : Fin (pairs (hand p d j))) :
    pairFee J w (put p d j i) =
      pairFee (selected (hand p d j)) (weight (hand p d j)) i := by
  simp only [pairFee,a.side,Deal.weight,Deal.fee,← a.costs]
  rfl

include c
theorem raw_boss (i : Fin n) : boss d i.val = (R.hub (R.ofAxis i)).val := by
  rw [boss,a.file]
  exact c.stack.root.data.hub i

theorem owner (i : Fin p) : mark d i.val = (R.hub (position q c i).val).val := by
  rw [mark,a.names.tip]
  exact a.raw_boss c _

theorem primary (i : Fin p) (b : Bool) :
    R.ofAxis ((layout τ).leg (i,b)) = (position q c i).val := by
  cases b
  · rfl
  obtain ⟨_,h⟩ := (q.raw c).visible
  have t := h.covers _ _ (Recording.label_pair τ (.inl i))
  exact (home_iff R _ _).mp t.symm

end Correct
end NR15.Tier.Market
