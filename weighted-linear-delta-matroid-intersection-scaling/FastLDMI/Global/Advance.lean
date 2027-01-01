import FastLDMI.Global.Query

/-! # Individual increments and relocation of the ordinary forest -/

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
theorem independent [DecidableEq W] {D₀ : Data T I} {c : Option ℕ} {i : Bool}
    (q : Query D₀ B y P i c) : B.Independent P := by
  obtain ⟨_,_,_,j,_⟩ := q.chosen
  exact j.independent

omit w in
def travel (s : Labeled T I K W) (δ : T → ℤ) (keep : Bool)
    (j : Moved T I K W) : Labeled T I K W :=
  ⟨changedTo s.raw δ keep j,s.label.raise δ⟩

omit w in
theorem written (r : Runtime T I K W) (y : Face T I K)
    (a : Mounted r.seed r.digits y r.mem) (c : Clean r.mem.snap) :
    moved r.mem δ U false = display (y.raise δ) (Panel.ordinary (y.raise δ) U) := by
  rw [a.1]
  exact moved_empty a.2 c

omit w in
theorem ordinary_travel {B' : Numeric.Tree T W} (s : Labeled T I K W)
    (a : Stored B s) (c : Clean s.raw.mem.snap)
    (h : Numeric.Valid s.raw.seed s.raw.digits B' (s.label.raise δ))
    (o : Ordinary (s.label.raise δ) U)
    (g : Ground B' D (s.label.raise δ) U) :
    Stored B' (travel s δ false (U,D)) := by
  have j : Mounted s.raw.seed s.raw.digits (s.label.raise δ) (moved s.raw.mem δ U false) := by
    rw [written s.raw s.label a.mounted c]
    exact ⟨rfl,Panel.start a.actual.exact h o⟩
  exact ⟨j,h.signs,g⟩

theorem advance_bill {d j : ℕ} (e : d ≤ 44+cpu.cfg.left.len*15)
    (a : j ≤ k.step*cpu.n*cpu.data.M*cpu.n) :
    16+(2+(16+1+j+1+1+d)) ≤ unitCost cpu v k*cpu.n := by
  have := w.parts w.pos
  omega

theorem license_advance {x P d} :
    (engine cpu).Good x A₀ b → (cache cpu v).clear x → (cache cpu v).height x ≤ (engine cpu).peak →
    Query (engine cpu).data x.tree ((engine cpu).face x) P true none → (cache cpu v).picked x P →
    x.tree.Width ((engine cpu).face x).chart P true (x.tree.limit none (List.finRange m)) d →
    ∃ out p, (engine cpu).call x (Engine.upCommand x P true d) out p ∧
    (engine cpu).views.ok (x.tree.shorten d) out ∧ (engine cpu).views.face out = ((engine cpu).face x).raise (x.tree.prices d) ∧
    (cache cpu v).clear ⟨x.tree.shorten d,out⟩ ∧ (cache cpu v).height ⟨x.tree.shorten d,out⟩ ≤ (cache cpu v).height x ∧ p ≤ unitCost cpu v k*(engine cpu).n := by
  intro g c _ q pick width
  obtain ⟨s,h⟩ := engine_good g
  have a : Clear cpu.data.M x.raw := c
  obtain ⟨U,D,⟨j,op,price⟩,ready,shift⟩ := w.moves.advance h s.actual a.clean
    (a.plain s h) q pick width
  let δ := x.tree.prices d
  have e : cpu.motion.advance (askInput x.tree x.raw.raw P d).val (U,D) j := by
    change cpu.motion.advance (scene x.tree x.raw.raw.grid x.raw.raw.mem
      x.raw.raw.digits P,d) (U,D) j
    rw [s.mounted.1]
    exact op
  obtain ⟨t,put,pay⟩ := move_out cpu.cfg.left x.raw.raw δ false (U,D)
  have run : command cpu x.tree x.raw.raw (.raise P true d δ)
      (changedTo x.raw.raw δ false (U,D)) (2+(16+1+j+1+1+t)) := by
    apply branch_true rfl
    exact chain_of (Action.run (op:=cpu.motion.advance) (askInput x.tree x.raw.raw P d) e) put
  have h' := h.raise List.mem_finRange (independent q) width
  let out := travel x.raw δ false (U,D)
  have clean : Clear cpu.data.M out := ⟨a.vacant,fun _ _ => rfl,ready.normal⟩
  have level : (cache cpu v).height ⟨x.tree.shorten d,out⟩ ≤ (cache cpu v).height x := by
    change pressure cpu.data.M x.raw.label.chart.live U ≤ pressure _ _ x.raw.raw.mem.snap.tree
    by_cases l : 128*cpu.data.M < x.raw.label.chart.live.card
    · exact (shift l).drop le_rfl
    rw [pressure_low (Nat.le_of_not_lt l)]
    exact Nat.zero_le _
  exact ⟨out,_,graph x run rfl,ordinary_travel x.raw s a.clean h' ready.ordinary ready.toGround,
    rfl,clean,level,w.advance_bill pay price⟩

end Covered

end
end FastLDMI.Global
