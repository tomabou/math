import FastLDMI.Global.Align

/-! # Sizes and the selected individual-branch proof -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

variable {s s' : Labeled T I K W} {p : Driver T I K W} {v : Vouchers} {z : Zone}
  {r r' : Runtime T I K W} {q : Request T W} {P : Finset W} {a : W → ℕ}
  {δ : T → ℤ} {G : Square T I K}

open Action Pulse

variable {t m : ℕ} {cpu : Machine t m I K} {dsk : Runtime (Fin t) I K (Fin m)}
  {cell : State t m I K} {node : Frame t m I K}

open Numeric.Machine

variable [DecidableEq K]

namespace Covered
variable {k : Prices} (w : Covered cpu v k)
    {A₀ : Mat (Axes (Fin t) I) K} {b : I → ℤ}

include w

omit w in
def note (s : Labeled T I K W) (r : W → ℕ) : Labeled T I K W :=
  ⟨putAnswer s.raw r,s.label⟩

omit w in
theorem noted (a : Stored B s) (r : W → ℕ) :
    Stored B (note s r) := ⟨a.mounted,a.signs,a.ground⟩

omit w in
theorem note_active (q : Active p v z s) (r : W → ℕ) :
    Active p v z (note s r) := by
  refine ⟨q.phase,fun b => ?_,fun b => ?_⟩
  · have u := q.high b
    exact ⟨u.exposed,u.table,u.normal,u.marked⟩
  have l := q.low b
  exact ⟨l.active,l.small,l.normal⟩

omit w in
theorem note_clear (q : Clear M s) (r : W → ℕ) :
    Clear M (note s r) := ⟨q.vacant,q.clean,q.normal⟩

theorem pay_step {l j : ℕ} (a : 0 < l) (z : j ≤ k.step*cpu.n*cpu.data.M*l) :
    128+j ≤ unitCost cpu v k*l := by have := w.parts a; omega

theorem license_sizes {x z} :
    (engine cpu).Normal x A₀ b → (cache cpu v).active z x → (cache cpu v).height x ≤ (engine cpu).peak → 0 < ((engine cpu).live x).card →
    ((engine cpu).face x).chart.stopped →
    ∃ out p, (engine cpu).call x .sizes out p ∧
    (engine cpu).views.ok x.tree out ∧ (engine cpu).views.face out = (engine cpu).face x ∧
    x.tree.Light ((engine cpu).live x) (engine cpu).data.M ((engine cpu).views.size out) ∧
    (∀ P, x.tree.Selection ((engine cpu).live ⟨x.tree,out⟩) (engine cpu).data.M ((engine cpu).views.size out) .individual P →
      (cache cpu v).picked ⟨x.tree,out⟩ P) ∧ (cache cpu v).active z ⟨x.tree,out⟩ ∧ (cache cpu v).height ⟨x.tree,out⟩ ≤ (cache cpu v).height x ∧ p + (cache cpu v).reserve z ⟨x.tree,out⟩ ≤ (cache cpu v).reserve z x + unitCost cpu v k*(engine cpu).data.M := by
  intro g c _ pos _
  obtain ⟨s,h⟩ := engine_good g.toGood
  obtain ⟨r,⟨j,op,price⟩,good,pick⟩ := w.widths.sizes (g.ready pos) s.ground.grid
  have run : command cpu x.tree x.raw.raw .sizes (putAnswer x.raw.raw r)
      (13+1+j+1+1+17) := by
    have e : cpu.motion.sizes (sizeInput x.tree x.raw.raw).val r j := by
      change cpu.motion.sizes (x.tree,x.raw.raw.grid,x.raw.raw.mem.active) r j
      rw [s.live]
      exact op
    apply chain_of (Action.run (sizeInput x.tree x.raw.raw) e)
    exact ⟨rfl,rfl⟩
  refine ⟨note x.raw r,_,graph x run rfl,noted s r,rfl,good,pick,note_active c r,le_rfl,?_⟩
  have b := w.pay_step cpu.data.large price
  change 16+(13+1+j+1+1+17)+(cache cpu v).reserve z x ≤ (cache cpu v).reserve z x + unitCost cpu v k*cpu.data.M
  omega

end Covered

end
end FastLDMI.Global
