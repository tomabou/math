import NR15.Flag.PaleContacts
import NR15.Flag.PaleAgenda

/-! A partial two-row extraction suffices. No entries for old white
arms are read. The hub is retained even when it is itself white. -/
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

local notation "M" => removeStem F (Hubs.hub R k)
local notation "J" => axis F (Hubs.hub R k)
local notation "f₁" => trial z k
local notation "A₁" => contact z
local notation "origin" => Pale.index (unit d) b

variable {π : ↥(Children z k) → ℕ} (g : Agenda d b π n)

variable (u : Pair d b) {names : (d b).Slot → ℕ} {x : Contacts F}
abbrev face (j : (d b).Slot) := coords d ⟨b,j⟩

structure Display (u : Pair d b) (names : (d b).Slot → ℕ) (x : Contacts F) : Prop where
  inj : Function.Injective names
  mark : x.2.1.1 = names (unit d b)
  listed : DNS.Stack.Lists x.1.1 ((univ.filter (accepts d b)).image names)
  order : ∀ i, accepts d b i → x.1.2 (names i) = stamp d b i
  first : x.2.2.1.1 = trial z k (lo u)
  second : x.2.2.2.1 = trial z k (hi u)
  heavy : ∀ i, accepts d b i → x.2.1.2 (names i) = trial z k (face (d:=d) (b:=b) i)
  left : ∀ i, accepts d b i →
    x.2.2.1.2 (names i) = (contact z).val (face (d:=d) (b:=b) i) (lo u)
  right : ∀ i, accepts d b i →
    x.2.2.2.2 (names i) = (contact z).val (face (d:=d) (b:=b) i) (hi u)

theorem face_wing {i : (d b).Slot} (n : i ≠ unit d b) :
    face (d:=d) (b:=b) i = faces d b i := by
  cases i with
  | none => exact (n rfl).elim
  | some i => rfl

include retain
theorem Display.sparse (r : Display u names x) :
    Contacts.Stored x names (stamp d b) (accepts d b) (a₁ u) (a₂ u) := by
  have v : accepts d b (unit d b) := Or.inl rfl
  have eq : face (d:=d) (b:=b) (unit d b) = J := congrArg (axis F) retain
  refine ⟨⟨_,v⟩,r.listed,r.order,fun i e => ?_,fun i e => ?_⟩
  · rw [Contacts.row,r.mark,a₁,row]
    by_cases t : i = unit d b
    · rw [ite_eq_left (congrArg _ t),ite_eq_left t,r.first]
    rw [ite_eq_right (mt (r.inj.eq_iff.mp) t),ite_eq_right t,r.left i e,r.left _ v,
      r.heavy i e,eq,face_wing t]
  rw [Contacts.row,r.mark,a₂,row]
  by_cases t : i = unit d b
  · rw [ite_eq_left (congrArg _ t),ite_eq_left t,r.second]
  rw [ite_eq_right (mt (r.inj.eq_iff.mp) t),ite_eq_right t,r.right i e,r.right _ v,
    r.heavy i e,eq,face_wing t]
end Pale
end NR15.Flag.Ordered
