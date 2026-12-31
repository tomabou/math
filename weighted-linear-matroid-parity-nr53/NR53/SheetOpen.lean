import NR53.CollectSource
import NR53.DuoStack
import NR53.ReduceCost
import NR53.DuoEmit
import NR53.DuoArchive

/-! The full state maintained by the search supplies all conditions for extracting the old dictionary. Its size is measured by the actual number of records. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Packing
variable {d₀ : IndexStack F} {I : Type*} {σ δ : ℝ}

theorem fixed_unroll : Fixed F (unroll (F:=F)) := by
  have z := (Fixed.var (F:=F) (X:=Depot F)).pair (Fixed.num 0)
  have c := z.seq fixed_start
  exact c.fst.fst.fst.fst.pair (c.fst.fst.fst.snd.pair c.snd)

def unpackCost (z : Depot F) : ℝ :=
  (Collect.result (unroll z)).2 + Roll.span (unroll z)

def openingFee (b n : ℕ) := Collect.fee b n + ((n:ℝ)+1)

def packedArchive (z : Depot F) := Reduce.Duo.pass z.1.1.1.1.1 (initialArchive z)

def opening (z : Depot F) : ℝ :=
  max (unpackCost z) (Reduce.expense (initialArchive z).1 z.1.1.1.1.1)

theorem Source.condensed (z₀ : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (t : InSync (layout τ) C s x) (b : Quotes.Exact n (start z 0) x.2) :
    ∃ α, Archived (layout τ) α (nowPrice n z) x false (packedArchive z) ∧
      opening z = openingFee (initialArchive z).1 n := by
  obtain ⟨α,a,f⟩ := z₀.archive c t b
  obtain ⟨β,q⟩ := a.compact
  refine ⟨β,?_,?_⟩
  · rw [packedArchive,z₀.filed.length]
    exact q
  have e : (unroll z).1.1.1 = n := z₀.filed.length
  rw [opening,unpackCost,openingFee,a.length,f,Roll.span,e,Collect.fee,z₀.filed.length,
    Reduce.expense,Reduce.line]
  push_cast
  exact max_eq_left (by nlinarith)

set_option maxHeartbeats 1000000 in
theorem Full.opened (b : Full A w L J S l (z,x,v) d₀) :
    ∃ (n : ℕ) (τ : Reprice.Task (Name p S) n) (α : Spin.Structure (Fin n)),
      z.1.1.1.1.1 = n ∧
      Holds A w L J S (layout τ) z.1.1.1.1.2 v l x ∧ InSync (layout τ) (readable n x) (shades n x) x ∧
      Archived (layout τ) α (nowPrice n z) x false (packedArchive z) ∧
      opening z = openingFee (initialArchive z).1 n := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := b.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,c⟩ := b.ready
  have y : N = n := c.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (start z 0) x.2 := b.split
  rw [h.filed.length] at t
  obtain ⟨α,a,f⟩ := h.condensed c m t
  refine ⟨n,τ,α,h.filed.length,g,⟨rfl,rfl,m.axes.symm ▸ m.pair⟩,a,f⟩

end NR53.Branched
