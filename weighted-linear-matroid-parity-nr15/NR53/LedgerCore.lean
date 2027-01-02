import NR53.IndexSeed
import NR53.ThinShift
import NR53.IndexHop
import NR53.LedgerAt

/-! At height zero the pin points to the unique original mate. The ordinary name follows from the initial physical placement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff

section
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {l : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {N : Family F (Fin n) (Name p S)} {B : Hubs N (Name p S)}
  {e : LocalAxes J S ≃ Fin r} {place : End p S → Fin n}
  {y : Ordinary.Key F} {b : Mem ℕ} {Y : Mat F r p}
open Packing Wedge.Recover

theorem base_memory
    (q : SignedChart Y e w L B place f y.1)
    (u : ∀ i : Fin p, b i.val = (B.tip (.inl i)).val) :
    let x := start (seed y) 0
    let l := IndexStack.seed F n p y.1.1.2.1 b
    let τ := original q.toPhysical w L
    Readable (Drain.identified τ (realId p S))
      (IndexStack.memory l (small n y.1.1.1.2) (Front.paint n x.1.1)) x f := by
  let x := start (seed y) 0
  let l := IndexStack.seed F n p y.1.1.2.1 b
  let τ := original q.toPhysical w L
  let M := small n y.1.1.1.2
  have z := q.toPhysical
  have o : OnRoot B x.1.1 := q.on_root y.2
  have inj : Function.Injective (fun i : Fin p => y.1.1.2.1 (b i.val)) := by
    intro i j v
    change x.1.1.1.1.2.1 (b i.val) = x.1.1.1.1.2.1 (b j.val) at v
    rw [z.initial_tags o u,z.initial_tags o u,Fin.val_inj] at v
    exact Sum.inl.inj (z.old_tags ((B.own _).symm.trans ((congrArg B.ofAxis v).trans (B.own _))))
  apply (Readable.hubs (x:=x) q.layout).mpr
  intro k r
  obtain ⟨i,t,v,r'⟩ := z.labeled x.1.1 k r
  have g : y.1.1.2.1 (b i.val) = (B.hub k).val :=
    (z.initial_tags o u i).trans (congrArg (fun j => (B.hub j).val) t)
  have id : τ.name (B.hub k) = realId p S i := by
    rw [← t,z.hub_slot]
    exact τ.right _
  refine ⟨namedLeaves B x.1.1 k,.leaf (B.own _) ⟨_,t,by rw [← t];exact B.diff _⟩
    (fun _ _ => rfl) i id r' ?_⟩
  have h : l.2.1 (B.hub k).val (piles n x (B.hub k)).2.1 =
      Slot.single (false,i.val,(B.tip (.inl i)).val) :=
    (IndexStack.start_at inj g).trans (by rw [u])
  unfold IndexStack.memory
  rw [IndexStack.node_eq,IndexStack.wide_eq,h,r']
  refine ⟨∅,Sample.atom _ _,iff_of_false (notMem_empty _) (z.initial_two _),?_⟩
  intro E a _
  refine Entry.binary (fun j l => v j (Packing.point_mem.mp l)) ?_
  rw [Packing.point_set]
  exact direct_pair i _ _ _ (fun j l => v j l)

end

/-! One invariant ties together the dictionary, forest, raw answer masks and all live and dormant pages. -/
section
variable {V Y : Selection p} {Z : Selection r} {i₀ : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {l : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
open Packing
variable {y : Surface F} {d₀ : IndexStack F} {opt : ℕ × ℕ × Bool}

def prepareLedger (p : ℕ) (y : Surface F) :=
  IndexStack.seed F y.1.1.1.1.1.1 p y.2.2.2.1 y.2.2.1

structure Documented (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (l : Answer) (y : Surface F) (d₀ : IndexStack F) : Prop where
  sparse : Light S y.1
  ready : Ready A w J S L y.1
  shared : ∃ (n : ℕ) (τ : Reprice.Task (Name p S) n)
      (C : Matrix (Fin n) (Fin n) F) (s : Fin n → ℤ),
      Source A w J S τ C s y.1 ∧ Holds A w L J S (layout τ) y.1.1.1.1.1.2 y.2.2 l y.2.1 ∧
        Indexed τ y.1 d₀

namespace Documented
variable (e : Documented A w L J S l y d₀)
include e

theorem rooted : Rooted A w L J S y.1.1.1.1.1.2 l y := by
  obtain ⟨n,τ,C,s,q,v,_⟩ := e.shared
  exact ⟨e.ready,n,τ,C,s,q,v⟩

theorem read (b : Feasible A w L J S) (hi : S.Nonempty)
    (lim : 5*y.1.1.1.1.1.2 ≤ opt.1^12) : (requestAt y.1 d₀ r p l opt).Fits A w L := by
  obtain ⟨n,τ,C,s,q,v,k⟩ := e.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,c⟩ := e.ready
  have u : N = n := c.length.symm.trans q.filed.length
  subst N
  exact indexed_read q c b v.mask e.sparse k hi lim

end Documented

end

/-! Building the leaf directory uses exactly the initial pair addresses and no witness arguments. -/
section
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {l : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {N : Family F (Fin n) (Name p S)} {B : Hubs N (Name p S)}
  {e : LocalAxes J S ≃ Fin r} {place : End p S → Fin n}
  {y : Ordinary.Key F} {b : Mem ℕ} {Y : Mat F r p}
open Packing

theorem indexed_seed (q : SignedChart Y e w L B place f y.1)
    (z : ∀ i : ↥S, y.2 i.val.val = (B.tip (.inr i)).val)
    (u : ∀ i : Fin p, b i.val = (place (.inl i,false)).val)
    (v : Light S (seed y)) :
    Indexed (original q.toPhysical w L) (seed y) (prepareLedger p (load y b)) := by
  have c : realRows B y.1 := fun i => by rw [← z];exact v.2 i
  obtain ⟨h₁,h₂⟩ := q.toPhysical.initial_sizes c
  have g : f = dummyRow (original q.toPhysical w L) :=
    funext fun i => propext (original_gates q.toPhysical i)
  refine ⟨Nat.zero_lt_one,(neat q.layout).mpr
    (thin_start q.toPhysical.old_tags (fun _ => rfl)),h₂,h₁,?_⟩
  unfold prepareLedger
  rw [← g,show (load y b).1.1.1.1.1.1 = n from q.layout.length]
  exact base_memory (b:=b) q (fun i => by rw [q.toPhysical.tip_slot];exact u i)

end

end NR53.Branched
