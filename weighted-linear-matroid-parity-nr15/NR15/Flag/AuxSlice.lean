import NR15.Flag.AuxKeep
import NR15.Flag.Publication

/-! At a cell's lower boundary the exact trial is just the
equal-price restriction of the recorded physical reading. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

structure Boundary (x : Cabinet F) (a : Node N) (z : Layer R p s h P)
    (k : H) : Prop where
  pin : a.1 = R.hub k
  site : a.1 ∈ region x a
  space : ∀ i, i ∈ region x a ↔ R.ofAxis i = k
  cost : ∀ i ∈ region x a, lowerFee x a i = Drain.before R p h i
  raw : ∀ i ∈ region x a, Slice.trial x a.2 i.val = Shadow.raw z k (axis F i)
  pair : ∀ i ∈ region x a, ∀ j ∈ region x a, Slice.inside x a.2 i.val j.val = z.K i j

theorem boundary (u : Release x A τ f pay Y g T z q)
    (l : g < Level.depth x (R.hub k).val)
    (own : Level.Own x N) (sums : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val)) :
    Boundary x (R.hub k,g) z k := by
  have c := u.slice.cell (R.own k) l.le
  have e (i : Fin N) : i ∈ region x (R.hub k,g) ↔ R.ofAxis i = k := by
    unfold region
    rw [Set.mem_toFinset,← c]
    rfl
  have w (i : Fin N) (v : i ∈ region x (R.hub k,g)) : g < Level.depth x i.val := by
    apply (u.slice.active u.data i).mp
    rw [(e i).mp v,← R.own k]
    exact (u.slice.active u.data _).mpr l
  exact ⟨rfl,(e _).mpr (R.own _),e,
    fun i v => (u.slice.lower u.data z).price (w i v) sums own,
    fun i v => u.slice.source u.data ((e i).mp v) z (w i v),
    fun i v j t => u.slice.entry u.data z (w i v) (((e i).mp v).trans ((e j).mp t).symm)⟩

def sample (x : Cabinet F) (a : Node N) (i : Fin N) :=
  if lowerFee x a a.1 = lowerFee x a i then Slice.trial x a.2 i.val else 0

def internal (x : Cabinet F) (a : Node N) (i j : Fin N) :=
  if lowerFee x a i + lowerFee x a j = 0 then projected x a i j else 0

namespace Boundary
variable (b : Boundary x a z k) (u : i ∈ region x a) (v : j ∈ region x a)
include b u

theorem exact_read : sample x a i = trial z k (axis F i) := by
  rw [sample,b.cost _ b.site,b.cost _ u,b.raw _ u,b.pin]
  exact (Shadow.read z (atom ((b.space _).mp u))
    (show solid (Drain.before R p h) (Drain.before R p h i) (axis F i) from by
      intro j t
      exact congrArg _ (by_contradiction fun n => t (by simp [axis,n])))).symm

end Boundary
end NR15.Flag.Aux
