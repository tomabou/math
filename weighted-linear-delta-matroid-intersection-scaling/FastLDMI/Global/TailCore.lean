import FastLDMI.Global.HighCall

/-! # Clipped rows after dense and sparse consumption -/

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

variable {cfg : Panel.Solver T I K} {π : Tail.Pricer T I K}

theorem direct_normal (c : Tail.Ready cfg N u γ) (a : Actual A α y f)
    (h : Numeric.Valid A α B y) (r : Clean f) (n : ¬ y.chart.stopped) (M : ℕ) :
    let q := ((DTree.Admission.clean cfg).full α true (display y f)).val
    Tier.Normal M q.snap.bank All q.snap.tree := by
  apply Tail.linked (v:=(Panel.invocation (DTree.Admission.clean cfg) α true y f).val)
    (Panel.full_val ..)
  obtain ⟨_,_,_,_,_,s⟩ := c.certified
  obtain ⟨_,_,j,k⟩ := a.forest
  have ok := (Service.success j h a.projects).mpr n
  exact Tier.Request.dense .dense s.provision.all.scale s.provision.all.window rfl s.direct
    a.available j k (Tier.Inventory.Account.free (show Tier.EmptyOn f.bank All from r))
      (want:=true) (fun _ => ok) M

theorem unmarked_normal (c : Tail.Ready cfg N u γ) (a : Actual A α y f)
    (h : Numeric.Valid A α B y) (r : Clean f) (m : Tier.Normal M f.bank All f.tree) :
    let q := ((DTree.Admission.clean cfg).single α (display y f)).val
    Tier.Normal M q.snap.bank All q.snap.tree := by
  let p := DTree.Admission.clean cfg
  have d : (p.ask (display y f)).val = true ↔ ¬ y.chart.stopped := (c.check a h).1
  change Tier.Normal M (p.single α (display y f)).val.snap.bank All
    (p.single α (display y f)).val.snap.tree
  rw [Panel.Solver.single,bind_val,test_val]
  split
  · exact direct_normal c a h r (d.mp (by assumption)) M
  exact m

theorem consume_normal (c : Tail.Ready cfg N u γ) (a : Actual A α y f)
    (h : Numeric.Valid A α B y)
    (o : Lower.Active cfg N γ R ρ z f)
    (m : Tier.Normal cfg.threshold f.bank All f.tree)
    (p : Lower.Active cfg N γ R ρ z (Lower.consume cfg π α z.marked (display y f)).val.snap) :
    let q := (Lower.consume cfg π α z.marked (display y f)).val
    Tier.Normal cfg.threshold q.snap.bank All q.snap.tree := by
  cases b : z.marked with
  | true => rw [b] at p; exact (p.funded b).normal
  | false => exact unmarked_normal c a h (o.clean b) m

theorem consume_valid {j : Bool} (h : Numeric.Valid A α B y) (u : y.Consume j y') :
    Numeric.Valid A α B y' ∧ y'.chart.live ⊆ y.chart.live := by
  rcases u with ⟨_,rfl⟩|⟨_,_,_,_,t,_,_,_,rfl⟩
  · exact ⟨h,Subset.rfl⟩
  exact ⟨(h.pivot t).watch _,sdiff_subset⟩

theorem seek_pos (p : 0 < M) (u : ℕ) (z : Zone) : 0 < Dynamic.seek M u z := by
  unfold Dynamic.seek
  split
  · exact p
  exact Nat.mul_pos p (by omega)

end
end FastLDMI.Global
