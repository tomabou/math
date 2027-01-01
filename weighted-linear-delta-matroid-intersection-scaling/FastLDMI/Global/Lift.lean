import FastLDMI.Global.Move

/-! # High movements and their simultaneous height and energy accounts -/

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
theorem strict_raise (q : Strict y) (δ : T → ℤ) : Strict (y.raise δ) := by
  rintro e ⟨s,h⟩
  exact q e ⟨s,by simpa [Chart.gap,Face.raise,Chart.priceUp] using h⟩

omit w in
def highOut (s : Labeled T I K W) (δ : T → ℤ) (j : Moved T I K W × Square T I K)
    (C : Cargo T I K) :
    Labeled T I K W := ⟨lifted s.raw δ j s.label.chart.mat C,s.label.raise δ⟩

omit w in
theorem high_travel {B' : Numeric.Tree T W} (a : Stored B s) (q : Active p v z s)
    (h : z.high = true)
    (n : Numeric.Valid s.raw.seed s.raw.digits B' (s.label.raise δ))
    (g : Base B' D (s.label.raise δ) U) (t : FullTable (s.label.raise δ) U G)
    {C : Cargo T I K} (c : p.high.ready (s.label.raise δ) U C) :
    let out := highOut s δ ((U,D),G) C
    Stored B' out ∧ Active p v z out := by
  have r := q.high h
  have b := ordinary_travel s a r.clean n g.ordinary (D:=D) ⟨g.grid,g.located⟩
  refine ⟨⟨b.mounted,b.signs,b.ground⟩,q.phase,fun _ =>
    ⟨written _ _ a.mounted r.clean,⟨G,C,rfl,t,c⟩,g.clipped,?_⟩,by simp [h]⟩
  exact r.marked.imp id (fun f => strict_raise f _)

theorem high_bill {d j e₀ e₁ u₀ : ℕ} {U U' : Store (Axes (Fin t) I) K}
    (h : Shift cpu.data.M U U' 2)
    (e : d ≤ 80+cpu.cfg.left.len*15+u₀)
    (u : u₀ + e₁ ≤ e₀ + k.high*cpu.data.M)
    (a : j ≤ k.step*cpu.n*cpu.data.M*cpu.data.M) :
    16+(2+(3+(2+(3+(27+1+j+1+1+d))))) + (charge cpu.data.M v.cap v.energy U' + e₁) ≤
    (charge cpu.data.M v.cap v.energy U + e₀) + unitCost cpu v k*cpu.data.M := by
  have g := w.parts cpu.data.large
  have b := Shift.charge_le (M:=cpu.data.M) (R:=v.cap) (τ:=v.energy) w.axes w.dim.square w.dim.cover h
  omega

theorem license_high {x z P d} :
    (engine cpu).Good x A₀ b → (cache cpu v).ready z x → (cache cpu v).height x ≤ (engine cpu).peak →
    z.high = true → Query (engine cpu).data x.tree ((engine cpu).face x) P false z.cap →
    x.tree.Width ((engine cpu).face x).chart P false (x.tree.limit z.cap (List.finRange m)) d →
    (z.high = true → z.cap = some 1) →
    ∃ out p, (engine cpu).call x (Engine.upCommand x P false d) out p ∧
    (engine cpu).views.ok (x.tree.shorten d) out ∧ (engine cpu).views.face out = ((engine cpu).face x).raise (x.tree.prices d) ∧
    (cache cpu v).active z ⟨x.tree.shorten d,out⟩ ∧
      (cache cpu v).height ⟨x.tree.shorten d,out⟩ ≤ (cache cpu v).height x + rise (engine cpu).data.M z ∧ ∀ i ∈ P,
      p + (cache cpu v).reserve z ⟨x.tree.shorten d,out⟩ ≤ (cache cpu v).reserve z x + unitCost cpu v k*breadth (engine cpu).data.M cpu.scale z (d i) := by
  intro g c bound high q width e
  obtain ⟨s,h⟩ := engine_good g
  have now : Active cpu v z x.raw := c.1
  have live := now.high high
  obtain ⟨G,C,ex,table,ready⟩ := live.table
  have h' := h.raise List.mem_finRange (independent q) width
  rw [e high] at q width
  obtain ⟨U,D,G',⟨j,op,price⟩,post,tbl,shift⟩ :=
    w.moves.high h s.actual.exact (live.base s h) table q width
  have loss := w.preserves h (live.base s h) table q width op
  have update := w.major.update h (live.base s h) table h' post tbl ready
    (fun b => w.heightBound (x:=x) b bound) shift loss
  rw [← s.live] at update
  let z₀ : Extra (Fin t) I K := ((G,x.raw.label.chart.mat),C)
  let C' := (cpu.high.update x.raw.raw.mem.active U C).val
  let δ := x.tree.prices d
  have e : cpu.motion.high (highInput x.tree x.raw.raw P z₀ d).val ((U,D),G') j := by
    change cpu.motion.high (scene x.tree x.raw.raw.grid x.raw.raw.mem
      x.raw.raw.digits P,G,d) ((U,D),G') j
    rw [live.exposed]
    exact op
  obtain ⟨t,put,pay⟩ := lift_out cpu.cfg.left x.raw.raw δ cpu.high z₀ ((U,D),G')
  have run : command cpu x.tree x.raw.raw (.raise P false d δ)
      (lifted x.raw.raw δ ((U,D),G') x.raw.label.chart.mat C')
      (2+(3+(2+(3+(27+1+j+1+1+t))))) := by
    apply branch_false rfl
    apply decode_some now.phase
    apply branch_true high
    apply decode_some ex
    exact chain_of (Action.run (op:=cpu.motion.high) (highInput x.tree x.raw.raw P z₀ d) e) put
  have a := high_travel s now high h' post tbl update.1
  refine ⟨highOut x.raw δ ((U,D),G') C',_,graph x run rfl,a.1,rfl,a.2,?_,?_⟩
  · rw [rise,if_pos high]
    exact Shift.grow (q:=2) shift le_rfl
  intro i _
  simp only [cache,reserve,breadth,high,if_true]
  rw [ex]
  exact w.high_bill shift pay update.2 price

theorem license_raise {x z P d} :
    (engine cpu).Good x A₀ b → (cache cpu v).ready z x → (cache cpu v).height x ≤ (engine cpu).peak →
    Query (engine cpu).data x.tree ((engine cpu).face x) P false z.cap →
    x.tree.Width ((engine cpu).face x).chart P false (x.tree.limit z.cap (List.finRange m)) d →
    (z.high = true → z.cap = some 1) →
    ∃ out p, (engine cpu).call x (Engine.upCommand x P false d) out p ∧
    (engine cpu).views.ok (x.tree.shorten d) out ∧ (engine cpu).views.face out = ((engine cpu).face x).raise (x.tree.prices d) ∧
    (cache cpu v).active z ⟨x.tree.shorten d,out⟩ ∧
      (cache cpu v).height ⟨x.tree.shorten d,out⟩ ≤ (cache cpu v).height x + rise (engine cpu).data.M z ∧ ∀ i ∈ P,
      p + (cache cpu v).reserve z ⟨x.tree.shorten d,out⟩ ≤ (cache cpu v).reserve z x + unitCost cpu v k*breadth (engine cpu).data.M cpu.scale z (d i) := by
  intro g c r q width h
  cases e : z.high with
  | true => exact w.license_high g c r e q width h
  | false => exact w.license_low g c r e q width h

end Covered

end
end FastLDMI.Global
