import NR15.Tier.TpEncode
import NR53.EchoGrid
import NR53.RectPin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}
open NR53.Repair
variable {K : Matrix (Fin n) (Fin n) F} {σ : Option (Fin n × Fin n)}
  {f : Fin n → F}
local notation "px" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "py" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst (hopBack x)))))
local notation "rx" => startHubs R (Prod.fst (Prod.fst x))
local notation "ry" => w.peel.hubs

local notation "sy" => startHubs ry (Prod.fst (Prod.fst (hopBack x)))
local notation "az" => Prod.fst (Prod.snd (Prod.fst (Prod.fst x)))

namespace Pulse
open NR53.Phys.Uncut
local notation "cx" => eqRow D (Prod.fst (Prod.fst x))
local notation "bx" => Family.B (trimmed D (Prod.snd (Prod.fst (Prod.fst (Prod.fst x)))))

open Stages
variable {boss : Fin n}

theorem visible (w : Look R x P) : w.res.Visible := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  obtain ⟨E,g,z,_,v₀⟩ := EchoCheck.ranked w.state.root.lit
  have u : Shows (contact x) (z.picked w.state.root.lit) := z.show_new w.state.root.lit
  intro k q m e
  have t : w.res.full (R.ofAxis (R.hub k)) := by rw [R.own];exact e
  have f : E.full (R.ofAxis (R.hub k)) := (u.full _).mp ((w.view.full _).mpr t)
  rw [R.own] at f
  exact v₀ k q m f

theorem exterior (g : Stacked R x P) (t : Bands.Ordered n x) :
    Desk.Exterior rx (shade n x) h := by
  have p : Bands.Forest rx (piles n x) (shade n x) :=
    (Bands.neat g.root.data).mp t
  intro k a q
  have l : Slim rx (shade n x) := p.exactSize.slim
  obtain ⟨j,v,b,u⟩ := l.pair (k:=R.ofAxis k) q
  let i := R.hub (R.ofAxis k)
  have y : R.ofAxis i = R.ofAxis k := R.own _
  have r (s : Fin n) (w₀ : R.ofAxis s = R.ofAxis k) : s = i ∨ s = j :=
    or_iff_not_imp_left.mpr (u _ w₀)
  have c : R.hub (R.ofAxis i) = i := by rw [y]
  exact ⟨i,j,⟨⟨c,v.trans y.symm,Ne.symm b,fun l g => r l (g.trans y)⟩,
    q _ y,q _ v,fun e => a (y.symm.trans e)⟩,r k rfl⟩

theorem above (g : Stacked R x P) :
    Graded bx (shade n x) Bool.not ∧ ∃ b, MonoRow (shade n x) b cx :=
  ⟨g.root.lit.color,g.root.lit.mono⟩

theorem separate (w : Look R x P)
    (b : ∀ i, shade n x i = true → ¬w.res.dark (R.ofAxis i) → InCore R h i)
    (k : Fin n) (u : w.guide.point k ≠ w.guide.point h) :
    Petal.Solo w.guide k := by
  intro r t
  by_contra z
  have m : w.res.full (R.ofAxis k) :=
    by_contra fun e => z (w.res.singleton t e).symm
  obtain ⟨i,q,f⟩ := Resolution.has_row m (above w.state).1 t (Ne.symm z)
  have d := b i f (fun p => w.res.inactive p ((w.res.same q).mp m))
  apply u
  apply w.guide.group.mpr
  change w.res.together (R.ofAxis k) (R.ofAxis h)
  rwa [← d]

end Pulse
end NR15.Chamber

