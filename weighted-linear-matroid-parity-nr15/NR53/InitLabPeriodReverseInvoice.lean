import NR53.InitLabPeriodReverseData
import NR53.RescanMask

/-! The reindexing labels read the live bit array from the ordinary answer and the gate lookup from the complete current depot. Virtual lengths are read from its already available thin copy. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
namespace Reversal
variable {a : Reversal F} {x : I → Reversal F}

theorem paid_source (x : I → Reversal F) (h : Budget T)
    (w : ∀ i, ((x i).width:ℝ) ≤ T i) :
    Paid F (input ∘ x)
      (fun i => Stock.Cargo.sourceAt (x i).cargo (x i).labels (x i).lengths) T := by
  have u := Paid.input (F:=F) (T:=T) (a:=input ∘ x)
  have c := u.fst.fst.fst
  have y := u.snd.fst.fst
  have v := c.fst.fst.fst
  have p := (v.pair u.snd.fst.snd.snd.fst).seq
    (paid_currentLengths (fun i => ((x i).width,Uncut.thin (x i).kit.sheet)) h w)
  have b := y.snd.snd.snd.fst
  have g := y.fst.snd.fst.fst.fst.snd.fst
  have l := (v.pair (c.fst.fst.snd.pair c.fst.snd.fst)).pair
    (b.pair (g.pair u.fst.fst.snd.fst.snd))
  exact c.pair (l.pair (p.congr fun _ => lengths_thin _ _))

theorem paid_live (x : I → Reversal F) (h : Budget T)
    (w : ∀ i, ((x i).rows:ℝ) ≤ T i) :
    Paid F (input ∘ x) (live ∘ x) T := by
  have u := Paid.input (F:=F) (T:=T) (a:=input ∘ x)
  exact (u.fst.fst.fst.fst.snd.fst.pair u.fst.fst.snd.fst.snd).seq
    (pay_card (fun i => (x i).rows) (fun i => (x i).answer.2) h w)

end Reversal
end Bound
end

/-! An envelope for the measured forward execution. Quantities bounding the scans and saved tables are checked by the proof and never included in the input. -/
section
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
namespace Reversal
variable {a : Reversal F} {x : I → Reversal F}

structure Service (a : Reversal F) (rank H N : ℕ) : Prop where
  sound : a.cargo.Sound rank H a.limit N
  rank_le : rank ≤ a.scale^12
  cap : a.scale^12 ≤ N
  depth : 4*(H+2)+5+a.limit ≤ 10000*a.scale^4
  fits : Wave.FitsAt a.cargo.launch a.addresses
  linear : Restart.linear a.labels ≤ 4*(N:ℝ)

structure Invoice (a : Reversal F) (δ t : ℝ) (rank H N : ℕ) : Prop where
  service : Service a rank H N
  room : 1 ≤ t
  tags : ((a.pairs+a.width:ℕ):ℝ) ≤ t
  scan : (a.rows:ℝ) ≤ t
  reader : readBudget N rank (H+2) a.limit ≤ t
  ordinary : a.cargo.short = true → Wave.ordinaryFee δ a.scale N ≤ t
  slow : a.cargo.short = false → Wave.allowance δ rank N ≤ t

variable {t₀ : ℝ} {r₀ h₀ N₀ : I → ℕ}

theorem Invoice.axes (v : Invoice a δ t₀ rank H N) : (a.width:ℝ) ≤ t₀ :=
  (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans v.tags

theorem paid_forward (x : I → Reversal F) (e : 0 < δ) (u : δ ≤ 1/2)
    (g : ∀ i, Invoice (x i) δ (T i) (r₀ i) (h₀ i) (N₀ i)) :
    Paid F (input ∘ x) (forward ∘ x) T := by
  have h : Budget T := fun i => (g i).room
  refine (paid_source x h (fun i => (g i).axes)).seq ?_
  exact Stock.Cargo.forward_switch (a:=cargo ∘ x) (z:=labels ∘ x)
    (m:=r₀) (H:=h₀) (d:=limit ∘ x) (N:=N₀) e u h
    (fun i => (g i).tags) (fun i => (g i).scan) (fun i => (g i).service.sound)
    (fun i => (g i).reader) (fun i => (g i).service.rank_le)
    (fun i => (g i).service.cap) (fun i => (g i).service.depth)
    (fun i => (g i).service.fits) (fun i => (g i).service.linear)
    (fun i => (g i).ordinary) (fun i => (g i).slow) (lengths ∘ x)

end Reversal
end Bound
end

end NR53.Branched.Rescan.Period
