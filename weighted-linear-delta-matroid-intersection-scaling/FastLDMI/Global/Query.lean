import FastLDMI.Global.Size

/-! # Physical executions for common and individual width trials -/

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
theorem ready_trial {x : Frame t m I K} (a : Stored x.tree x.raw)
    (r : (cache cpu v).ready z x) (l : z.high = false) :
    Low cpu.data.M x.tree x.raw.raw.grid x.raw.label z x.raw.raw.mem.snap :=
  Active.trial (p:=cpu) (v:=v) r.1 l a (r.2 l)

theorem license_ask {x z P} :
    (engine cpu).Good x A₀ b → (cache cpu v).ready z x → (cache cpu v).height x ≤ (engine cpu).peak → z.high = false →
    Query (engine cpu).data x.tree ((engine cpu).face x) P false z.cap →
    ∃ out p, (engine cpu).call x (Engine.askCommand x P false z.cap) out p ∧
    (engine cpu).views.ok x.tree out ∧ (engine cpu).views.face out = (engine cpu).face x ∧
    x.tree.Width ((engine cpu).face x).chart P false (x.tree.limit z.cap (List.finRange m)) ((engine cpu).views.answer out) ∧
    (cache cpu v).ready z ⟨x.tree,out⟩ ∧ (cache cpu v).height ⟨x.tree,out⟩ ≤ (cache cpu v).height x ∧ ∀ i ∈ P, p + (cache cpu v).reserve z ⟨x.tree,out⟩ ≤ (cache cpu v).reserve z x +
      unitCost cpu v k*breadth (engine cpu).data.M cpu.scale z ((engine cpu).views.answer out i) := by
  intro g c _ low q
  obtain ⟨s,h⟩ := engine_good g
  obtain ⟨r,j,op,good,price⟩ := w.widths.trial h s.actual (ready_trial s c low) q
  let u := x.tree.limit z.cap (List.finRange m)
  have run : command cpu x.tree x.raw.raw (.width P false u) (putAnswer x.raw.raw r)
      (2+(3+(16+1+j+1))+1+17) := by
    have e : cpu.motion.trial z (askInput x.tree x.raw.raw P u).val r j := by
      change cpu.motion.trial z (scene x.tree x.raw.raw.grid x.raw.raw.mem
        x.raw.raw.digits P,u) r j
      rw [s.mounted.1]
      exact op
    have t : Active cpu v z x.raw := c.1
    apply chain_of
    · apply branch_false rfl
      apply decode_some t.phase
      exact Action.run (op:=cpu.motion.trial z) (askInput x.tree x.raw.raw P u) e
    exact ⟨rfl,rfl⟩
  refine ⟨note x.raw r,_,graph x run rfl,noted s r,rfl,good,
    ⟨note_active (p:=cpu) (v:=v) c.1 r,c.2⟩,le_rfl,?_⟩
  intro i m
  have b := w.pay_step (cpu.data.large.trans_le (breadth_least _ _ z (r i))) (price i m)
  change 16+(2+(3+(16+1+j+1))+1+17)+(cache cpu v).reserve z x ≤
    (cache cpu v).reserve z x + unitCost cpu v k*breadth cpu.data.M cpu.scale z (r i)
  omega

theorem license_individual {x P} :
    (engine cpu).Good x A₀ b → (cache cpu v).clear x → (cache cpu v).height x ≤ (engine cpu).peak →
    Query (engine cpu).data x.tree ((engine cpu).face x) P true none → (cache cpu v).picked x P →
    ∃ out p, (engine cpu).call x (Engine.askCommand x P true none) out p ∧
    (engine cpu).views.ok x.tree out ∧ (engine cpu).views.face out = (engine cpu).face x ∧
    x.tree.Width ((engine cpu).face x).chart P true (x.tree.limit none (List.finRange m)) ((engine cpu).views.answer out) ∧
    (cache cpu v).picked ⟨x.tree,out⟩ P ∧ (cache cpu v).clear ⟨x.tree,out⟩ ∧ (cache cpu v).height ⟨x.tree,out⟩ ≤ (cache cpu v).height x ∧ p ≤ unitCost cpu v k*(engine cpu).n := by
  intro g c _ q a
  obtain ⟨s,h⟩ := engine_good g
  have u : Clear cpu.data.M x.raw := c
  obtain ⟨r,⟨j,op,price⟩,good⟩ := w.widths.individual h s.actual u.clean (u.plain s h) q a
  let t := x.tree.limit none (List.finRange m)
  have run : command cpu x.tree x.raw.raw (.width P true t) (putAnswer x.raw.raw r)
      (2+(16+1+j+1)+1+17) := by
    have e : cpu.motion.individual (askInput x.tree x.raw.raw P t).val r j := by
      change cpu.motion.individual (scene x.tree x.raw.raw.grid x.raw.raw.mem
        x.raw.raw.digits P,t) r j
      rw [s.mounted.1]
      exact op
    apply chain_of
    · apply branch_true rfl
      exact Action.run (op:=cpu.motion.individual) (askInput x.tree x.raw.raw P t) e
    exact ⟨rfl,rfl⟩
  refine ⟨note x.raw r,_,graph x run rfl,noted s r,rfl,good,a,note_clear u r,le_rfl,?_⟩
  exact (by omega : 16+(2+(16+1+j+1)+1+17) ≤ 128+j).trans (w.pay_step w.pos price)

end Covered

end
end FastLDMI.Global
