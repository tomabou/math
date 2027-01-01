import FastLDMI.Tier.Tiny.Lift

/-! # Keeping all roots unaffected by a local fee increase -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

def payment (P : Book V K) (o : V → ℤ) : Book V K := {P with pay := o}

namespace Payment
variable {d : Disk V K}
omit [Fintype V]

theorem tile (s : Span C a) (u : ∀ i, C i → o i = o' i) :
    (payment P o).tile a q M = (payment P o').tile a q M := by
  have h : o ∘ a = o' ∘ a := funext fun i => u _ (s.mem i)
  change Table.mk _ (fun J => cost (o ∘ a) J - ∑ i, P.offset (a i)) _ _ =
    Table.mk _ (fun J => cost (o' ∘ a) J - ∑ i, P.offset (a i)) _ _
  rw [h]
  rfl

theorem atom (v : Atom (payment P o) Y C M L B) (u : ∀ i, C i → o i = o' i) :
    Atom (payment P o') Y C M L B :=
  ⟨v.openAt,v.zero,v.alt,v.coord⟩

theorem stem (v : Stem (payment P o) C h q M l f p) (u : ∀ i, C i → o i = o' i) :
    Stem (payment P o') C h q M l f p := by
  refine ⟨v.positive,v.center,v.ordinary,v.parity,v.ready,v.prices,?_,?_⟩
  · intro U _ _ a s
    rw [← tile s u]; exact v.base s
  intro U _ _ a s i y
  rw [← tile s u]; exact v.top s i y

theorem cluster (v : Cluster (payment P o) C h q M) (u : ∀ i, C i → o i = o' i) :
    Cluster (payment P o') C h q M := by
  refine ⟨v.center,v.mate,v.isolated,v.parity,?_,?_,?_⟩
  · intro p U _ _ a s q
    rw [← tile s u]; exact v.point p s q
  · intro U _ _ a s i y
    rw [← tile s u]; exact v.good s i y
  intro U _ _ a s i y
  rw [← tile s u]; exact v.covered s i y

theorem sheet (v : Sheet (payment P o) C x M) (u : ∀ i, C i → o i = o' i) :
    Sheet (payment P o') C x M :=
  ⟨v.fixed,fun i e => cluster (v.faces i e) (fun j z => u j z.1),
    v.block,v.price,v.skew,v.diag,v.border⟩

theorem branch (v : Tier.Branch (payment P o) C h q M l f x A) (u : ∀ i, C i → o i = o' i) :
    Tier.Branch (payment P o') C h q M l f x A :=
  ⟨stem v.toStem u,sheet v.low u,v.split,v.map⟩

theorem held (v : Holds (payment P o) P₀ C h d A M f) (u : ∀ i, C i → o i = o' i) :
    Holds (payment P o') P₀ C h d A M f := by
  refine ⟨v.start,v.mate,fun i z => (u i z).symm.trans (v.payment i z),v.hidden,v.sparse,v.valid,?_⟩
  intro U _ _ a s i j b c
  rw [← tile s u]; exact v.effect s i j b c

theorem stored (v : Stored (payment P o) Y C h q M y) (u : ∀ i, C i → o i = o' i) :
    Stored (payment P o') Y C h q M y := by
  generalize hv : payment P o = R at v
  induction v with
  | point a b => cases hv; exact .point (atom a u) ⟨b.singleton,b.fixed,b.read⟩
  | pair a b =>
    cases hv
    refine .pair (atom a u) ⟨b.two,b.ne,b.returnTo,b.parity,?_,b.read,b.unit,b.contact,b.price⟩
    have eq := b.amount
    change _ = o _ + o _ at eq
    rw [u _ ((b.two _).mpr (.inl rfl)),u _ ((b.two _).mpr (.inr rfl))] at eq
    exact eq
  | fork b k ih => cases hv; exact .fork (branch b u) fun i z => ih i z (fun j c => u j c.1) rfl
  | held b k => cases hv; exact .held ⟨stem b.toStem u,b.old,held b.held u,b.room,b.owner,b.entry⟩ k

theorem cache (v : Cache (payment P o) Y C u M) (w : ∀ i, C i → o i = o' i) :
    Cache (payment P o') Y C u M :=
  ⟨sheet v.toSheet w,fun i z => stored (v.stored i z) (fun j e => w j e.1)⟩

end Payment

end
end FastLDMI.Tier.Tiny
