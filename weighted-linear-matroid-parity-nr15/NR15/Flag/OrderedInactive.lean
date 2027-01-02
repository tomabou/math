import NR15.Flag.OrderedPlace
import NR15.Flag.OrderedCalendar

/-! A dormant part may be reused, including the numerical price
of each arm. Solver calls on active parts have the complete physical
input specification. -/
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
namespace Calendar
variable [Fintype U] {d : ↥(TF.Children z k) → Ledger F N L}
    (a : Data A τ f pay R p s h P T)
    (e : ∃ i, (h i).2.1 ≠ 0)
    (c : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (seen : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)

include a c safe in
theorem lower : Safe q (z.boss ⁻¹' T) :=
  safe_lower a.saved a.odd c.labels.1.forgetful safe

include a e c safe m seen in
theorem carry (idle : ¬Drain.active R h k) (u : ↥(TF.Children z k)) :
    (d u).Valid (Recover.restore z.split q z.boss P k) (R.hub k) p s := by
  have f := c.labels.1.forgetful
  have v := (Calendar.panel a e z c).sound safe
  have y := seen u
  have occ : u.val ∈ z.boss ⁻¹' T := by
    change z.boss u.val ∈ T
    rw [show z.boss u.val = k from u.prop]
    exact m
  refine ⟨TF.stutter a.saved a.odd f v m idle u.prop
    (c.labels.1.account.blank _ occ) y.pack,y.hues,?_⟩
  intro j i n
  have own := (Ledger.inside (z.loaded.shape a.odd) f y j i n).1
  have loc : R.ofAxis i = k := (z.belongs _).symm.trans ((congrArg z.boss own).trans u.prop)
  have len := head a.saved i
  rw [loc] at len
  have u₀ : (h (R.hub k)).1 = 0 := Nat.eq_zero_of_not_pos idle
  have out := y.prices j i n
  simpa [Drain.before,adjust,len,u₀] using out

variable [Fintype L] [DecidableEq F]

include a e c safe m seen in
theorem admissible : TF.Work d :=
  TF.work seen a.odd c.labels.1.forgetful a.saved (Calendar.panel a e z c |>.sound safe)
    m (c.sound (lower a c safe))

include a e c safe m seen in
theorem certify (r : Report d) :
    ∃ src : Fin r.seq.length → ∀ i, (d i).Slot,
      (∀ i, pins (post d) (address d) (select (unit d) (src i)) = (r.seq.get i).2) ∧
      (recordLedger z k (coords d) r.seq r.tint r.price (sum (named d) ∘ src)).Valid
        (Recover.restore z.split q z.boss P k) (R.hub k) p s :=
  TF.receive seen a.odd c.labels.1.forgetful a.saved (Calendar.panel a e z c |>.sound safe)
    m (c.sound (lower a c safe)) c.labels.1.account r

end Calendar
end NR15.Flag.Ordered
