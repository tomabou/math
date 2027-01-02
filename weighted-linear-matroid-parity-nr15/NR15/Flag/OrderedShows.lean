import NR15.Flag.OrderedCrossPrice

/-! A ledger records the exact associated-grade basis. The displayed
basis may include invisible lower-price terms left over from trimming. -/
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
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

namespace Shadow
open TF
variable {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
  {E : (Fin N → F) →ₗ[F] V}
  {x y : Fin N → F} {l : H} {b r : ℤ}
local notation "P₀" => Drain.before R p h
local notation "Area" => zone F (grove R k)

variable [Fintype L] [DecidableEq F]
  {d : ↥(TF.Children z k) → Ledger F N L}
  {X : ∀ i, Fin (d i).n → Fin N → F}

structure Shows (R : Hubs D H) (p s : Fin N → ℤ) (k : H) (d : Ledger F N L)
    (X : Fin d.n → Fin N → F) : Prop where
  here : ∀ i, X i ∈ zone F (grove R k)
  hue : ∀ i, solid s (d.tint i) (X i)
  aligned : ∀ i, Below p (d.price i) (X i) (d.column i)

theorem shows_exact (a : Shape R p s P)
    (f : (fun k => forget (Q k)) = P)
    {d : Ledger F N L} (g : d.Valid (Q k) (R.hub k) p s) :
    Shows R p s k d d.column :=
  ⟨fun i => zone_iff.mpr fun _ m => (Ledger.inside a f g i _ m).1,
     g.hues,fun i => Below.same (g.prices i)⟩

def live (d : ↥(TF.Children z k) → Ledger F N L)
    (X : ∀ i, Fin (d i).n → Fin N → F) (i : Cells d) :=
  extra (axis F (z.hubs.hub i.1.val)) (X i.1) i.2

def source (d : ↥(TF.Children z k) → Ledger F N L)
    (X : ∀ i, Fin (d i).n → Fin N → F) := raw z k ∘ live d X

variable (showing : ∀ i, Shows z.hubs (Drain.before R p h) s i.val (d i) (X i))

include showing
theorem visible (i : Cells d) : live d X i ∈ zone F (grove z.hubs i.1.val) := by
  rcases i with ⟨u,_|j⟩
  · exact atom (z.hubs.own u.val)
  exact (showing u).here j

theorem at_parent (i : Cells d) : live d X i ∈ Area :=
  individual (fun t h => (z.belongs t).symm.trans
    ((congrArg z.boss h).trans i.1.prop)) (visible showing i)

theorem vivid (i : Cells d) : solid s (tones d i) (live d X i) := by
  rcases i with ⟨u,_|j⟩
  · change solid s (s _) (axis F _)
    intro x h
    exact congrArg s (by_contradiction fun n => h (by simp [axis,n]))
  exact (showing u).hue j

theorem layered (i : Cells d) : Below P₀ (wages d i) (live d X i) (coords d i) := by
  rcases i with ⟨u,_|j⟩
  · apply Below.same
    change solid (Drain.before R p h) (Drain.before R p h _) (axis F _)
    intro x h
    exact congrArg _ (by_contradiction fun n => h (by simp [axis,n]))
  exact (showing u).aligned j

theorem starts (i : Cells d) :
    TF.start d i = if P₀ (R.hub k) = wages d i then source d X i else 0 :=
  (layered showing i).read_le (z:=z) (at_parent showing i)

end Shadow
end NR15.Flag.Ordered
