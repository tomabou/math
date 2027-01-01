import FastLDMI.Global.Change

/-! # Reconstructing an exposed chart on entry to an upper period -/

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

open Blocking.AxisPivot DTree.Admission

def maskBit (x : Memory T I K) (j : Axes T I) :=
  Pulse.view j
    (fun i => do
      let a ← Pulse.bit x.active i
      Pulse.test a (fun _ => ref false) (fun _ => ref true))
    (fun k => Pulse.view k (Pulse.bit x.snap.saved.saved) (Pulse.bit x.snap.saved.saved))

def pivotMask (a : Axis (Axes T I)) (x : Memory T I K) :=
  Pulse.mask a (maskBit x)

theorem pivotMask_val (a : Axis (Axes T I)) (x : Memory T I K) :
    (pivotMask a x).val = Tier.target x.active x.snap.saved := by
  ext j
  rcases j with i|i|i
  · by_cases h : i ∈ x.active <;>
      simp [pivotMask,mask_val,Axis.mem_bits,maskBit,Tier.target,Pulse.view,Pulse.bit,
        test_val,h]
  all_goals simp [pivotMask,mask_val,Axis.mem_bits,maskBit,Tier.target,Pulse.view,Pulse.bit]

theorem pivotMask_le (a : Axis (Axes T I)) (x : Memory T I K) :
    (pivotMask a x).time ≤ 4 + a.len*14 := by
  apply mask_le (n:=10)
  rintro (i|i|i)
  · by_cases h : i ∈ x.active <;> simp [maskBit,Pulse.view,Pulse.bit,test_time,h]
  all_goals exact show 9 ≤ 10 from by decide

variable [DecidableEq K]

def restore (cfg : Panel.Solver T I K) (A : Mat (Axes T I) K) (x : Memory T I K) := do
  let active ← ref x.active
  let snap ← ref x.snap
  let v ← ref snap.saved
  let o ← ref v.saved
  let s ← pivotMask cfg.both ⟨active,x.price,x.marks,⟨⟨o,v.visible,v.offset⟩,snap.bank,snap.tree⟩⟩
  let r ← Pulse.invoke (Blocking.AxisPivot.run cfg.fast cfg.both A s)
  Pulse.snd r

variable {cfg : Panel.Solver T I K} {ε S H C E : ℝ} {m : ℕ}

theorem to_empty {A : Mat (Axes T I) K} {J : Finset (Axes T I)}
    (a : Alt A) (z : Pivot A J A') (c : Alt A') : Reg A J := by
  have h : Reg A' ∅ := fun _ w i => w.1 i (by simp)
  simpa only [show J ∆ ∅ = J by ext; simp [mem_symmDiff]] using (z.reg a c ∅).mp h

noncomputable abbrev Allow (cfg : Panel.Solver T I K) (N u γ : ℕ) :=
  ∃ ε S H C E, Tier.Maximum.Budget cfg.fast ε S H C E cfg.both.len N cfg.threshold u γ

theorem recover_val (b : Tier.Maximum.Budget cfg.fast ε S H C E cfg.both.len N
    cfg.threshold u γ) (h : Actual A α y f) (c : Alt y.chart.mat) (w : Clean f) :
    (restore cfg A (display y f)).val = y.chart.mat := by
  have j : Tier.target y.chart.live f.saved = axes (univ \ y.chart.live) y.origin := by
    rw [Tier.target,h.origin w]
  let s := axes (univ \ y.chart.live) y.origin
  have p := (Blocking.AxisPivot.run_spec b.real cfg.both A s).1
  have q := p.swap (p.regular.mpr (to_empty h.exact.1 h.exact.2 c))
  simp only [restore,bind_val,ref_val,pivotMask_val]
  change (Blocking.AxisPivot.run cfg.fast cfg.both A (Tier.target y.chart.live f.saved)).value.2 = _
  rw [j]
  exact (Tier.pivot_unique h.exact.2 h.exact.1 c q).symm

theorem recover_charge (b : Tier.Maximum.Budget cfg.fast ε S H C E cfg.both.len N
    cfg.threshold u γ) (J : Finset (Axes T I)) :
    (Blocking.AxisPivot.run cfg.fast cfg.both A J).cost ≤ 2*γ*N^2*cfg.threshold := by
  have sc := (promoted b.real b.size).smaller b.real (r:=cfg.both.len) (by omega)
  have bound := ((Blocking.AxisPivot.run_spec b.real cfg.both A J).2.trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (rate_pos b.real).le)).trans
      (sc.pivot _)
  have e : (Blocking.AxisPivot.run cfg.fast cfg.both A J).cost ≤
      DTree.Admission.reserve C E ε N *
        ((cfg.both.len+1)*(cfg.both.len+1+cfg.threshold*J.card)) := by
    exact_mod_cast bound
  have w := Tier.Maximum.small b
  have p := sc.positive
  have v : J.card ≤ N := by
    have := card_le_univ J
    rw [← cfg.both.length_eq] at this
    omega
  exact e.trans ((Nat.mul_le_mul ((Tier.Maximum.reserve_le _).trans b.project)
    (Nat.mul_le_mul w (Nat.add_le_add (w.trans (Nat.le_mul_of_pos_left N p))
      (Nat.mul_le_mul_left cfg.threshold v)))).trans (le_of_eq (by ring)))

theorem recover_le (b : Tier.Maximum.Budget cfg.fast ε S H C E cfg.both.len N
    cfg.threshold u γ) (A : Mat (Axes T I) K) (x : Memory T I K) :
    (restore cfg A x).time ≤ 40*γ*N^2*cfg.threshold := by
  have e := recover_charge (A:=A) b (pivotMask cfg.both x).val
  have s := pivotMask_le cfg.both x
  have d := Tier.Maximum.small b
  have p := b.size.high
  have a : N ≤ γ*N^2*cfg.threshold :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans
      ((Nat.le_mul_of_pos_left _ (Tier.Maximum.pos b)).trans (Nat.le_mul_of_pos_right _ (by omega)))
  change 2+(2+(2+(2+((pivotMask cfg.both x).time+1+((1+
    (Blocking.AxisPivot.run cfg.fast cfg.both A (pivotMask cfg.both x).val).cost)+1+2))))) ≤ _
  simp only [Nat.mul_assoc] at a e ⊢
  omega

end
end FastLDMI.Global
