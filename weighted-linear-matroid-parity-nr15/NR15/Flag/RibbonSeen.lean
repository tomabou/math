import NR15.Flag.PaleObserve
import NR15.Flag.RibbonPort

/-! Feed already projected contact entries to the pale pair
selector. There is no extra trial read on old arms. -/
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




structure Projected (u : Pair d b) (x : Counter.Handle) (y : Counter.Lines F) : Prop where
  lo : y.2.1.1 = trial z k (Pale.lo u)
  hi : y.2.2.1 = trial z k (Pale.hi u)
  live : ∀ i, accepts d b i → i ≠ unit d b →
    y.1 (slotOf (d b) x i) = 0 ∧
    y.2.1.2 (slotOf (d b) x i) = a₁ u i ∧
    y.2.2.2 (slotOf (d b) x i) = a₂ u i

include st t in
theorem Projected.sparse (w : Projected u₀ x y) :
    Contacts.Stored (Counter.material (Counter.ready x,y)) (stamp d b)
      (stamp d b) (accepts d b) (a₁ u₀) (a₂ u₀) := by
  have h : Counter.slots x = Counter.visible (d b) :=
    (Counter.listed st).trans (Counter.retained t).symm
  have m (i : (d b).Slot) (p : accepts d b i) : stamp d b i ∈ Counter.slots x :=
    h.symm ▸ Counter.accept i p
  have v : accepts d b (unit d b) := Or.inl rfl
  have hmark : (Counter.material (Counter.ready x,y)).2.1.1 = stamp d b (unit d b) := rfl
  have inj : Function.Injective (stamp d b) := Counter.inject _
  refine ⟨⟨_,v⟩,?_,fun i p => Counter.identity (m i p),?_,?_⟩
  · change DNS.Stack.Lists (Counter.active x) (Counter.visible (d b))
    rw [← h]; exact Counter.names x
  · intro i p
    rw [Contacts.row,hmark]
    by_cases e : i = unit d b
    · rw [ite_eq_left (congrArg (stamp d b) e),a₁,row,ite_eq_left e]
      exact w.lo
    rw [ite_eq_right (mt inj.eq_iff.mp e)]
    obtain ⟨z,l,_⟩ := w.live i p e
    have u := (Counter.on_list (M:=y.1) (m i p)).trans z
    change _ - Counter.route (Counter.ready x) y.1 (stamp d b i) * _ = _
    rw [u,zero_mul,sub_zero]
    exact (Counter.on_list (M:=y.2.1.2) (m i p)).trans l
  intro i p
  rw [Contacts.row,hmark]
  by_cases e : i = unit d b
  · rw [ite_eq_left (congrArg (stamp d b) e),a₂,row,ite_eq_left e]
    exact w.hi
  rw [ite_eq_right (mt inj.eq_iff.mp e)]
  obtain ⟨z,_,l⟩ := w.live i p e
  have u := (Counter.on_list (M:=y.1) (m i p)).trans z
  change _ - Counter.route (Counter.ready x) y.1 (stamp d b i) * _ = _
  rw [u,zero_mul,sub_zero]
  exact (Counter.on_list (M:=y.2.2.2) (m i p)).trans l

end Pale
end NR15.Flag.Ordered

