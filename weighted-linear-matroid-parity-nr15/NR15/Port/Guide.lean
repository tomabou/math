import NR15.Port.Ports
import NR53.RestartRange
import NR15.Root.MdRipen
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Postorder NR53.Branched.Reduce.Peel
variable {S : Selection m} {J : Selection p} {w : Fin p → ℤ} {L : Prices m h}
  {e : Reprice.Task (Ordinary.Name p S) n} {i : Fin n} {z : Depot F}
  {y : Tableau F} {v : Addr} {l : Ordinary.Answer} {M : Mat F m p}
  {α β : Spin.Structure (Fin n)} {c : Upper (Fin n)}
  {A B : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ μ : Replace.Packet F}
  {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C : Matrix (Fin n) (Fin n) F}
  {Y : Restart.Labels} {bits : Mem Bool}

def guide (n p m : ℕ) (z : Depot F) (v : Addr) (l : Ordinary.Answer) : Restart.Labels :=
  ((n,p,m),v,z.1.1.1.2.1,l.2)

def spots (Y : Restart.Labels) : Mem Bool :=
  tab false Y.size fun j => Y.tags.1 j || Y.tags.2.1 j

def index (Y : Restart.Labels) : Addr :=
  (Y.loc.1,tab 0 Y.size Y.old,Y.loc.2.2)

def localIndex (Y : Restart.Labels) : Mem ℕ :=
  tab 0 Y.size fun i => if spots Y i then Y.old i else i

def Own (e : Reprice.Task (Ordinary.Name p S) n) (i : Fin n) : Fin n :=
  if i ∈ realm e then Recording.label e i else i

def Identified (Y : Restart.Labels) (e : Reprice.Task (Ordinary.Name p S) n) :=
  Locates Y (layout e) e.place.toEmbedding

theorem identify (f : Filed e C χ z) (a : Names (layout e) v) (b : Masks l J S) :
    Identified (guide n p m z v l) e :=
  ⟨rfl,rfl,rfl,a,b.one,fun _ _ => rfl,fun _ => rfl,f.head⟩

namespace Identified
variable (g : Identified Y e)
include g

theorem size : Y.size = n := Locates.size g

theorem names (i : Fin n) : Y.old i.val = (Recording.label e i).val := by
  obtain ⟨⟨j,b⟩,rfl⟩ := e.place.surjective i
  simpa [Recording.label,Reprice.Task.name,Reprice.Task.snd] using Locates.owner g j b

theorem real (i : Fin n) : spots Y i.val = true ↔ i ∈ realm e := by
  rw [spots,g.size,tab_in _ _ i.isLt,Bool.or_eq_true,Locates.first g,Locates.second g]
  constructor
  · rintro (⟨j,h⟩|⟨j,h⟩)
    · exact ⟨(j,false),h.symm⟩
    · exact ⟨(j,true),h.symm⟩
  rintro ⟨⟨j,(_|_)⟩,rfl⟩
  · exact .inl ⟨j,rfl⟩
  · exact .inr ⟨j,rfl⟩

theorem owner (i : Fin n) : localIndex Y i.val = (Own e i).val := by
  simp only [localIndex,g.size,tab_in _ _ i.isLt,g.real,g.names,Own]
  split <;> rfl

theorem labels (i : Fin n) : (index Y).2.1 i.val = (Recording.label e i).val := by
  simp only [index,g.size,tab_in _ _ i.isLt,g.names]

theorem addr : Names (layout e) (index Y) := by
  have u := Locates.loc g
  refine ⟨u.tip,fun i => ?_,u.one⟩
  change (index Y).2.1 (Y.loc.1 i.val) = _
  rw [u.tip,g.labels]
  change (Recording.label e (e.fst (.inl i))).val = (e.snd (.inl i)).val
  simp [Recording.label]

theorem dummy (i : Fin n) : Y.tags.2.2.2 i.val = true ↔ dummyRow e i := by
  rw [Locates.last g]
  exact Iff.rfl

end Identified


end NR15.Port
