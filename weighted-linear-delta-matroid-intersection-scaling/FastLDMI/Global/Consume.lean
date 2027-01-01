import FastLDMI.Global.TailCore

/-! # Tail steps with the actual observed mask -/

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
theorem low_output {post : Face T I K → Prop} {m : Memory T I K}
    (s : Labeled T I K W) (h : Active p v z s) (q : Stored B s) (l : z.high = false)
    (g : ∃ y, Mounted s.raw.seed s.raw.digits y m ∧ post y)
    (u : ∀ y, post y → Numeric.Valid s.raw.seed s.raw.digits B y ∧
      y.chart.live ⊆ s.label.chart.live)
    (a : Lower.Active p.cfg p.n v.exchange p.base p.rootFactor z m.snap)
    (b : (site (twice B) s.raw.grid).accepts m.snap.tree)
    (j : Tier.Normal p.data.M m.snap.bank All m.snap.tree) :
    let y := inferFace (output s.raw m) s.label post
    let out : Labeled T I K W := ⟨output s.raw m,y⟩
    Stored B out ∧ post y ∧ Active p v z out ∧ height p.data.M out ≤ height p.data.M s ∧
      m.marks = y.marks := by
  obtain ⟨y,d⟩ := inferred (output s.raw m) s.label g
  obtain ⟨v',sub⟩ := u _ d
  have size := (card_le_card sub).trans (h.low l).small
  exact ⟨⟨y,v'.signs,stays q.ground.grid sub,b⟩,d,⟨h.phase,by simp [l],fun _ => ⟨a,size,j⟩⟩,
    (pressure_low size m.snap.tree).le.trans (Nat.zero_le _),congrArg Memory.marks y.1⟩

theorem low_payment {l j e f : ℕ} (positive : 0 < l) (z : j+e ≤ f+lowerCost cpu v*l) :
    128+j+e ≤ f+unitCost cpu v k*l := by
  have := w.parts positive
  omega

theorem license_consume {x z} :
    (engine cpu).Normal x A₀ b → (cache cpu v).active z x → (cache cpu v).height x ≤ (engine cpu).peak → z.high = false →
    ∃ out p, (engine cpu).call x (.consume z.marked) out p ∧
    (engine cpu).views.ok x.tree out ∧ ((engine cpu).face x).Consume z.marked ((engine cpu).views.face out) ∧
    (cache cpu v).active z ⟨x.tree,out⟩ ∧ (cache cpu v).height ⟨x.tree,out⟩ ≤ (cache cpu v).height x ∧ p + (cache cpu v).reserve z ⟨x.tree,out⟩ ≤ (cache cpu v).reserve z x +
      unitCost cpu v k*(seek (engine cpu).data.M cpu.scale z + changed ((engine cpu).face x).marks ((engine cpu).views.face out).marks) := by
  intro g c _ low
  obtain ⟨s,h⟩ := engine_good g.toGood
  have now : Active cpu v z x.raw := c
  have on := now.low low
  have direction := w.low x.tree x.raw.raw.grid
  obtain ⟨p,a,b,e⟩ := Lower.consume_spec direction s.actual h on.active s.ground.located
  have n : Tier.Normal cpu.cfg.threshold x.raw.raw.mem.snap.bank All x.raw.raw.mem.snap.tree :=
    w.size.symm ▸ on.normal
  have norm := consume_normal direction.core s.actual h on.active n a
  rw [← s.mounted.1] at p a b e norm
  rw [w.size] at norm e
  generalize eq : Lower.consume cpu.cfg cpu.pricer x.raw.raw.digits z.marked x.raw.raw.mem = m₀
    at p a b e norm
  let y := inferFace (output x.raw.raw m₀.val) x.raw.label (x.raw.label.Consume z.marked)
  obtain ⟨st,d,act,lev,marks⟩ :=
    low_output (post:=x.raw.label.Consume z.marked) x.raw now s low p
      (fun _ j => consume_valid h j) a b norm
  have run : command cpu x.tree x.raw.raw (.consume z.marked) (output x.raw.raw m₀.val)
      (m₀.time+1+15) := by
    rw [command,eq]
    exact chain_of (Action.eval m₀) (committed _)
  refine ⟨⟨output x.raw.raw m₀.val,y⟩,_,graph x run rfl,st,d,act,lev,?_⟩
  change m₀.val.marks = y.marks at marks
  rw [marks] at e
  have pos := Nat.add_pos_left (seek_pos cpu.data.large cpu.scale z)
    (changed x.raw.label.marks y.marks)
  have pay := w.low_payment pos e
  simp only [cache,reserve,low,Bool.false_eq_true,if_false]
  exact (Nat.add_le_add_right (by omega : 16+(m₀.time+1+15) ≤ 128+m₀.time) _).trans pay

end Covered

end
end FastLDMI.Global
