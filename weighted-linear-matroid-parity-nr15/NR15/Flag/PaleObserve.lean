import NR15.Flag.PalePersist
import NR15.Flag.PaleClient

/-! Convert probes on the core ledger to the sparse contact data
specified for the current uncompressed layer. -/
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
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

open TF
namespace Pale
variable [Fintype U] {d : ↥(TF.Children z k) → Ledger F N L}
    (a : Data A τ f pay R p s h P T)
    (e : ∃ i, (h i).2.1 ≠ 0)
    (c : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (seen : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)



variable [Fintype L]

variable [DecidableEq F] (valid : ∀ i, (d i).Ranked (q i.val) (z.hubs.hub i.val))



variable {b : ↥(Children z k)} (retain : z.hubs.hub b.val = R.hub k)
    (plain : ∀ t : ↥(Children z k), t ≠ b → ∀ i, z.hubs.ofAxis i = t.val → s i = -1)
    (binary : ∀ i, s i = 1 ∨ s i = -1)

local notation "f₁" => trial z k
local notation "A₁" => contact z
local notation "origin" => Pale.index (unit d) b

variable {π : ↥(Children z k) → ℕ} (g : Agenda d b π n)


open Bundle
variable {d₀ : Ledger F N L} {x : Counter.Handle} {y : Counter.Lines F}
    {C : ℕ → Fin N → F} {V : ℕ → Finset L} {r : Mem ℤ} {p₀ q₀ : ℤ}
    {k₀ m₀ : ℕ}
    (st : Stores d₀ x.1)
    (t : Fringe.Shape d₀ (d b) k₀ m₀ C V r p₀ q₀)
    {u₀ : Pair d b}


def readFace (j : Fin N) (d : Ledger F N L) (i : d.Slot) :=
  extra (axis F j) d.column i
def slotOf (d : Ledger F N L) (x : Counter.Handle) (i : d.Slot) :=
  Counter.addr x (place d.n i)

structure Seen (u : Pair d b) (d₀ : Ledger F N L) (x : Counter.Handle) (y : Counter.Lines F) :
    Prop where
  lo : y.2.1.1 = trial z k (Pale.lo u)
  hi : y.2.2.1 = trial z k (Pale.hi u)
  backbone : ∀ i, Counter.enabled d₀ i → y.1 (slotOf d₀ x i) =
    trial z k (readFace (R.hub k) d₀ i)
  first : ∀ i, Counter.enabled d₀ i → y.2.1.2 (slotOf d₀ x i) =
    (contact z).val (readFace (R.hub k) d₀ i) (Pale.lo u)
  last : ∀ i, Counter.enabled d₀ i → y.2.2.2 (slotOf d₀ x i) =
    (contact z).val (readFace (R.hub k) d₀ i) (Pale.hi u)

include retain st t in
theorem Seen.display (w : Seen u₀ d₀ x y) :
    Display u₀ (stamp d b) (Counter.material (Counter.ready x,y)) := by
  have h : Counter.slots x = Counter.visible (d b) :=
    (Counter.listed st).trans (Counter.retained t).symm
  have m (i : (d b).Slot) (p : accepts d b i) : stamp d b i ∈ Counter.slots x :=
    h.symm ▸ Counter.accept i p
  have back (i : (d b).Slot) (p : accepts d b i) :
      ∃ j, Counter.enabled d₀ j ∧ stamp d b i = place d₀.n j ∧
        face (d:=d) (b:=b) i = readFace (R.hub k) d₀ j := by
    obtain ⟨j,ok,f,_,a⟩ := Counter.old t (X:=axis F (R.hub k)) i p
    refine ⟨j,ok,f,?_⟩
    change extra (axis F (z.hubs.hub b.val)) (d b).column i = _
    rw [retain]; exact a
  refine ⟨Counter.inject _,rfl,?_,fun i p => Counter.identity (m i p),w.lo,w.hi,?_,?_,?_⟩
  · change DNS.Stack.Lists (Counter.active x) (Counter.visible (d b))
    rw [← h]; exact Counter.names x
  · intro i p
    obtain ⟨j,t,r,v⟩ := back i p
    exact (Counter.on_list (M:=y.1) (m i p)).trans
      (by rw [r,v]; exact w.backbone j t)
  · intro i p
    obtain ⟨j,t,r,v⟩ := back i p
    exact (Counter.on_list (M:=y.2.1.2) (m i p)).trans
      (by rw [r,v]; exact w.first j t)
  intro i p
  obtain ⟨j,t,r,v⟩ := back i p
  exact (Counter.on_list (M:=y.2.2.2) (m i p)).trans
    (by rw [r,v]; exact w.last j t)

end Pale
end NR15.Flag.Ordered

