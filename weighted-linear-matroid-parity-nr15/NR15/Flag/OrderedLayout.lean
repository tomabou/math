import NR15.Flag.OrderedLedger

/-! The canonical flattened layout uses one slot for each child
stem and for each of its displayed arms. This is the whole physical
basis, in an order chosen by the implementation. -/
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
variable {u n : ℕ} {a b : ℤ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

namespace TF
variable [Fintype L] [DecidableEq F]
  (d : ↥(Children z k) → Ledger F N L)
abbrev Cells (d : ↥(Children z k) → Ledger F N L) :=
  Σ i, (d i).Slot

def unit (i : ↥(Children z k)) : (d i).Slot := none
def stamp (i : ↥(Children z k)) := place (d i).n
def post (a : Cells d) : Cells d := ⟨a.1,none⟩
def address (a : All (unit d)) : Cells d := ⟨a.1,a.2.val⟩
def faces (i : ↥(Children z k)) := (d i).slides
def named (i : ↥(Children z k)) := (d i).issues
def order (a : Cells d) := stamp d a.1 a.2
def coords (a : Cells d) := extra (axis F (z.hubs.hub a.1.val)) (d a.1).column a.2
def tones (a : Cells d) := extra (s (z.hubs.hub a.1.val)) (d a.1).tint a.2
def wages (a : Cells d) := extra ((Drain.before R p h) (z.hubs.hub a.1.val)) (d a.1).price a.2
variable {d} (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
  (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)

include good in
theorem boxes : ∀ i, Box (q i.val) (z.hubs.hub i.val)
    (unit d i) (faces d i) (named d i) (stamp d i) := fun i => (good i).pack

theorem costed : ∀ i, order d (address d i) = priority (unit d) (stamp d) i :=
  fun _ => rfl

include good in
theorem colored : ∀ i a, a ≠ unit d i → mono s (faces d i a) :=
  fun i => (good i).painted

include good in
theorem colors : ∀ i, solid s (tones d i) (coords d i) := by
  rintro ⟨i,_|j⟩
  · change solid s (s _) (axis F _)
    intro x h
    exact congrArg s (by_contradiction fun n => h (by simp [axis,n]))
  exact (good i).hues j

include good in
theorem rates : ∀ i, solid (Drain.before R p h) (wages d i) (coords d i) := by
  rintro ⟨i,_|j⟩
  · change solid (Drain.before R p h) (Drain.before R p h _) (axis F _)
    intro x h
    exact congrArg _ (by_contradiction fun n => h (by simp [axis,n]))
  exact (good i).prices j

include good odd forgetful in
theorem atlas : Atlas (owner (unit d)) (post d) (address d) z.hubs.hub
    (vector (unit d) (faces d)) (coords d) := by
  refine ⟨⟨fun i => rfl,?_,?_,?_,?_⟩,fun _ => rfl,?_⟩
  · rintro ⟨i,a⟩ e
    exact a.prop (Sigma.mk.inj e).2.eq
  · rintro ⟨i,a⟩ ⟨j,b⟩ e
    have t : i = j := congrArg Sigma.fst e
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (Sigma.mk.inj e).2.eq)
  · rintro ⟨i,a⟩ ⟨j,b⟩
    exact ⟨fun e => congrArg Subtype.val (show i = j from congrArg Sigma.fst e),by
      intro e
      have t : i = j := Subtype.ext e
      subst j
      rfl⟩
  · rintro ⟨i,_|j⟩
    · obtain ⟨a⟩ := has_arm odd forgetful (boxes good) i
      exact ⟨⟨i,a⟩,Or.inr rfl⟩
    exact ⟨⟨i,⟨some j,by simp [unit]⟩⟩,Or.inl rfl⟩
  rintro ⟨i,⟨_|j,m⟩⟩
  · exact (m rfl).elim
  rfl

end TF
end NR15.Flag.Ordered
