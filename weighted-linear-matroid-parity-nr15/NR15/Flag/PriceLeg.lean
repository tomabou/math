import NR15.Flag.OrderedActual
import NR15.Flag.PricePath
import NR15.Flag.GateTake

/-! Reading the price of a genuine surviving branch label. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Price
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Flag.Ordered NR15.Root.Tags Pf.Tag.Setting NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}
  {C : Type} {o : C → z.Tops} {v : C → Fin N → F}
  {labels : C → Finset L} {pay : L → ℤ} {own : z.Tops → Set L}

local notation "P₀" => Drain.before R p h
local notation "α₀" => Drain.before R p h (R.hub k)

variable {Q : H → Tagged F (Fin N) L} {B : Finset L}
  {u : Fin N → Fin N → F}


variable {head : H → Fin N}

def point (x : Leg Q head k B) :=
  Classical.choose (Function.ne_iff.mp x.alive)

def weight (p : Fin N → ℤ) (x : Leg Q head k B) := p (point x)

theorem live (x : Leg Q head k B) :
    response (coord F (head k)) x.value (point x) ≠ 0 :=
  Classical.choose_spec (Function.ne_iff.mp x.alive)

theorem term
    (a : Shape R p s P) (eq : (fun i => forget (Q i)) = P) (x : Leg Q R.hub k B) :
    solid p (weight p x) (response (coord F (R.hub k)) x.value) := by
  obtain ⟨_,_,_,g⟩ := x.valid
  have e := ((a.real _).bound (Real eq g)).1
  intro j t
  exact add_left_cancel (((e.read_pair _ _ t).1).trans
    ((e.read_pair _ _ (live x)).1).symm)

end NR15.Flag.Price

