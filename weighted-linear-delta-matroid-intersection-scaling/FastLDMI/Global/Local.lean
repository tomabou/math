import FastLDMI.Global.Advance

/-! # Low movements, retained directories and conserved credit -/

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
theorem balance_move (p : Driver T I K W) (v : Vouchers) (s : Labeled T I K W)
    (δ : T → ℤ) (h : z.high = false) (j : Moved T I K W) :
    reserve p v z (travel s δ z.marked j) = reserve p v z s := by
  simp only [reserve,h,Bool.false_eq_true,if_false,Lower.credit]
  cases z.marked <;> rfl

omit w in
theorem write_kept (q : Stored B s)
    (t : Tier.Rewrite.Certified s.raw.seed s.raw.mem.snap.saved s.label.chart.live
        (s.label.raise δ).chart.price (Tier.weight s.raw.digits s.label.marks)
        s.raw.mem.snap.bank U) :
    Mounted s.raw.seed s.raw.digits (s.label.raise δ) (moved s.raw.mem δ U true) := by
  refine ⟨?_,q.actual.exact,q.actual.projects,q.actual.available,t⟩
  have a := q.mounted.1
  have l := congrArg Memory.active a
  have b := congrArg Memory.price a
  have n := congrArg Memory.marks a
  change s.raw.mem.active = s.label.chart.live at l
  change s.raw.mem.price = s.label.chart.price at b
  change s.raw.mem.marks = s.label.marks at n
  unfold moved
  rw [l,b,n]
  rfl

omit w in
theorem low_travel {B' : Numeric.Tree T W} (a : Stored B s) (q : Active p v z s)
    (h : z.high = false)
    (n : Numeric.Valid s.raw.seed s.raw.digits B' (s.label.raise δ))
    (g : Ground B' D (s.label.raise δ) U)
    (k : Tier.Normal p.data.M s.raw.mem.snap.bank All U)
    (e : z.marked = true → Tier.Rewrite.Certified s.raw.seed s.raw.mem.snap.saved
      s.label.chart.live (s.label.raise δ).chart.price (Tier.weight s.raw.digits s.label.marks)
      s.raw.mem.snap.bank U)
    (o : z.marked = false → Ordinary (s.label.raise δ) U)
    (sz : p.cfg.threshold = p.data.M) :
    let out := travel s δ z.marked (U,D)
    Stored B' out ∧ Active p v z out := by
  have w := q.low h
  cases b : z.marked with
  | true =>
    have norm : Tier.Normal p.cfg.threshold s.raw.mem.snap.bank All U := by rwa [sz]
    exact ⟨⟨write_kept a (e b),n.signs,g⟩,q.phase,by simp [h],
      fun _ => ⟨⟨h,w.active.room,fun _ => ⟨norm,w.active.ledger⟩,w.active.clean⟩,
        w.small,k⟩⟩
  | false =>
    have c := w.active.clean b
    have u := ordinary_travel s a c n (o b) g
    have l := Lower.transport (n:=p.data.M) k c (Z:=.empty)
      (fun _ _ => rfl) (.inl le_rfl)
    exact ⟨u,q.phase,by simp [h],fun _ => ⟨⟨h,w.active.room,by simp [b],fun _ _ _ => rfl⟩,
      w.small,l⟩⟩

theorem low_bill {d j l : ℕ} (pos : 0 < l) (e : d ≤ 44+cpu.cfg.left.len*15)
    (a : j ≤ k.step*cpu.n*cpu.data.M*l) :
    16+(2+(3+(2+(16+1+j+1+1+d)))) ≤ unitCost cpu v k*l := by
  have := w.parts pos
  omega

end Covered

end
end FastLDMI.Global
