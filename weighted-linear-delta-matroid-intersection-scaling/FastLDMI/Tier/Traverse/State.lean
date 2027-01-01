import FastLDMI.Tier.Inventory.Hold
import FastLDMI.Unroll.Tape

/-!
# Opening large components to a prescribed depth and small ones fully

The depth is measured with the current lengths, including the length of
a held component before opening its file. Earlier files may refer to
different books. All data from one such book remain local to its block.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Traverse
open Polar Arbor Unroll Inventory Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}

structure Policy where
  threshold : ℕ
  limit : Option ℤ

def Policy.within (t : Policy) (i : ℤ) : Prop :=
  ∀ s, t.limit = some s → i ≤ s

structure State (V K : Type) extends Stripe V K where
  bank : Bin V K
  depth : V → ℤ

def State.part (x : State V K) (h : V) : V → Prop := fun i => x.m i = h

structure View (V K : Type) where
  origin : V
  row : V → K
  below : Store V K
  inner : Bin V K
  frame : Option (Batch.Frame V K)

structure Entry (V K : Type) where
  item : Event V K
  origin : V
  deck : Batch.Deck V K
  frame : Option (Batch.Frame V K)


variable {x y : State V K} {t : Policy} {z : View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}

structure Valid (t : Policy) (x : State V K) (a b : ℕ) : Prop where
  fixed : ∀ i, x.m (x.m i) = x.m i
  equal : ∀ i j, x.m i = x.m j → x.depth i = x.depth j
  nonneg : ∀ i, 0 ≤ x.depth i
  bounded : ∀ i, t.threshold ≤ size (x.part (x.m i)) → t.within (x.depth i)
  real : ∀ i, ∃ P M, Stored P x.bank (x.part (x.m i))
    (x.m i) x.q M (x.nodes (x.m i))
  budget : Account t.threshold x.bank All a b

def Allowed (t : Policy) (x : State V K) (h : V) (l : ℤ) :=
  t.threshold ≤ size (x.part h) → t.within (x.depth h + l)

structure Pick (t : Policy) (x : State V K) (h : V) (l : ℤ)
    (f : V → K) (B : Bed V K) (c : V → Twig V K) : Prop where
  fixed : x.m h = h
  tag : x.nodes h = .fork l f B c
  allowed : Allowed t x h l

def Stop (t : Policy) (x : State V K) :=
  ∀ h l f B c, ¬Pick t x h l f B c

def beginFrom (u : Store V K) (Y : Bin V K) : State V K :=
  ⟨stripe u,Y,fun _ => 0⟩

theorem initial {u : Store V K} (z : t.within 0) (p : Cache P Y All u M)
    (u₀ : Account t.threshold Y All a b) : Valid t (beginFrom u Y) a b := by
  refine ⟨fun i => p.fixed i trivial,fun _ _ _ => rfl,fun _ => le_rfl,fun _ _ => z,?_,u₀⟩
  intro i
  refine ⟨P,M,?_⟩
  change Stored P Y (group (stripe u) i) _ _ _ _
  rw [group_full]
  exact p.stored i trivial

namespace Valid
variable (a₀ : Valid t x a b)
include a₀

theorem stored (e : x.m h = h) :
    ∃ P M, Stored P x.bank (x.part h) h x.q M (x.nodes h) := by
  simpa only [e] using a₀.real h

theorem closed (h : V) : Closed All x.bank (x.part h) := by
  intro i j _ u
  obtain ⟨P,M,p⟩ := a₀.real i
  have e : x.m j = x.m i := p.inside (i:=i) rfl u
  simp only [State.part,e]

theorem accounts (h : V) :
    ∃ u v p q, Account t.threshold x.bank (x.part h) u v ∧
      Account t.threshold x.bank (fun i => ¬x.part h i) p q ∧ a = u+p ∧ b = v+q :=
  a₀.budget.partition ⟨fun _ => iff_of_true trivial (Classical.em _), fun _ m n => n m⟩
    (a₀.closed h)

theorem small (s : size (x.part h) < t.threshold) :
    ∀ i, x.part h i → x.bank.owner i = none := by
  obtain ⟨_,_,_,_,z,_⟩ := a₀.accounts h
  exact z.small s

theorem positive (u : Pick t x h l f B c) : 0 < l := by
  obtain ⟨_,_,w⟩ := a₀.stored u.fixed
  exact w.positive u.tag

end Valid

end
end FastLDMI.Tier.Traverse
