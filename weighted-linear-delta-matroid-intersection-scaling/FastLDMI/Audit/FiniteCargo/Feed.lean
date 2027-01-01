import FastLDMI.Audit.FiniteCargo.Plans
import FastLDMI.Global.Cot.Handle
import FastLDMI.Global.Passage.Form

/-! Each actual register write is made either by a leaf archive or by emitting a plan. The right half receives the register produced by the left half. -/

namespace FastLDMI.FiniteCargo
open LDMI Global Global.Slate Pulse
noncomputable section

variable {V W K : Type} {L : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K]
variable [Fintype V] [Fintype W] [DecidableEq K]

variable {σ : Solver K} {R : Register V W K}

omit [DecidableEq K] [Fintype W] [Fintype V] in
theorem Rows.archive (g : Rows L R) (v : Axis V) (i : V) (q : V → ℤ)
    {n : ℕ} (u : n < L) : Rows L (Cot.archive true v i q n R).val := by
  exact g.change i u (some ⟨(Spoke.newborn K v q i).val,none⟩)

theorem Rows.emit (g : Rows L R) (σ : Solver K) (v : Axis V) (ω : Axis W)
    (p : Slate.Plan V W K) (d : List (W → K)) (h : p.n < L) :
    Rows L (Slate.emitAt v ω σ p d R).val.2 := by
  let z := (Slate.load v p.sheet.x.q p.root p.sizes R).val
  let t := (Clay.accept (Slate.fin p.n) v ω (σ p.n) p.sheet d z).val
  exact g.change p.root h (some (Slate.save t))

variable (v : Axis V) (ω : Axis W) (T : MM.Seed) (M e : ℕ)
  (H : List Delivery.Tag) (Y : Finset W)

theorem Rows.feed (g : Rows L R)
    (f : Feed.Emitter (Slate.Plan V W K) W K (Register V W K))
    (ok : ∀ (t : Feed.Packet (Slate.Plan V W K) W K) (x : Register V W K),
      Rows L x → t.1.n < L → Rows L (f t x).val.2) (n : ℕ)
    {p : Feed.Stream (Slate.Plan V W K) W K} (h : Plans L p) :
    Rows L (Feed.build T ω M e H Y f n p R).val.2 := by
  induction n generalizing p R with
  | zero => exact g
  | succ n ih =>
    cases p with
    | nil => exact g
    | cons u l =>
      cases l with
      | nil =>
        exact ok u R g (h u List.mem_cons_self)
      | cons z l =>
        let p := u :: z :: l
        let x := (River.cut p p).val
        let d := Feed.build T ω M e H Y f n
        let a := (d x.1 R).val
        obtain ⟨i,j⟩ := h.split
        have m : Rows L a.2 := ih g i
        have k := ih m (j.transfer T ω M e H Y a.1)
        simp only [Feed.build,bind_val,Pulse.inspect,Feed.start,Feed.graft,
          Pulse.fst,Pulse.snd,Pulse.join,ref_val]
        exact k

theorem Rows.build (g : Rows L R) (σ : Solver K) (n : ℕ)
    {p : Feed.Stream (Slate.Plan V W K) W K} (h : Plans L p) :
    Rows L (Feed.build T ω M e H Y (Slate.emitter v ω σ) n p R).val.2 :=
  g.feed ω T M e H Y (Slate.emitter v ω σ)
    (fun t _ k u => k.emit σ v ω t.1 t.2 u) n h

theorem Rows.create (q : Passage.Device V W) (σ : Solver K) {x : Cot.Physical V W K}
    (g : Rows L x.1) {b : Manual.Entry V W K} {S : Manual.Script V W K}
    (h : Fits L (b::S)) : Rows L (Passage.create q σ b S x).val.1 := by
  let Y := (Passage.marks q.ω q.c.d b.scope).val
  have w := h.dispatch x.2.2 plans_nil
  simp only [Passage.create,Tape.form,bind_val,ref_val,Pulse.fst,Pulse.snd,Pulse.join,Pulse.cons]
  exact g.build q.c.v q.ω q.seed q.base q.bits q.tags Y σ (q.bits+1) w

end
end FastLDMI.FiniteCargo
