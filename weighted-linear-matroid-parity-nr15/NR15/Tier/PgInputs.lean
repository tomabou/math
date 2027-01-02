import NR15.Tier.PeWhole
import NR15.Tier.PfBudget
import NR15.Tier.NeCorrected
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
open NR53.Phys.Bands NR53.Phys.Reader.Collect
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
variable {d₀ : ℕ} {a₀ : Fin n → Fin n} {Z : Mem Bool} {b₁ : Bank.New F n}

open NR15.Radius NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
local notation "S₀" => batch n d p H v old newer z x

open NR15.Filtered NR15.Reel NR15.Log NR53.Branched.Refill
open Matrix
variable {κ κ' : Replace.Packet F} {μ : Fin n → Prop}


set_option maxHeartbeats 1800000 in
theorem prior_bundle (e : Bar.File τ z x d)
    (b : Holds A w L J S (Branched.layout τ) d v l x) :
    Reel.Bundle n (prior n z x).2 (S₀).run.runs.1 (Middle.incoming n z x) := by
  let t := stageJob n (prior n z x).1 (prior n z x).2
  let lit := (prior n z x).1.1.2.1
  let y := Compressed.packetStart (lit,t)
  have q := Transit.packed e.reader.valid e.reader.uses
  exact ⟨(earlier_orderly e b).2,Transit.pivots y, Transit.displacement y (Compressed.samples z.2 y),
     ⟨q.blocks,q.center,q.gets⟩,rfl⟩

structure Probe (op : Sparse.Diagonal F) (ls : Log.Pair F) (H : ℕ)
    (G D : Matrix (Fin n) (Fin n) F) : Prop where
  old : Log.Valid n ls.1
  new : Log.Valid n ls.2
  units : IsUnit (product n ls.1) ∧ IsUnit (product n ls.2)
  lines : ∀ i, Line op G i
  action : D = (product n ls.2)⁻¹ * G * product n ls.1
  sizes : Review.Shots (6*H*n) ls

set_option maxHeartbeats 2000000 in
theorem Material.probe
    (a : Material τ A c L J l z x (S₀) labels solver X W u B ν G D)
    (e : Bar.File τ z x d)
    (b : Holds A w L J S (Branched.layout τ) d v l x)
    (o : Observe J (chosen p old) (chosen p newer))
    (iss : Issuer F) (h : HotSolves solver)
    (bb : Old.basis n (prior n z x).2 (prior n z x).2.1 = B)
    (al : Alike (prior n z x).2 (S₀).tape (hits (Branched.layout τ) old newer)) :
    Probe (Review.hot_output solver (S₀).run).2.2
      (Review.woven (Middle.incoming n z x) solver (S₀).run) H G D := by
  obtain ⟨α,q,A₀,B₀,g,_⟩ := a.lower.low.board
  have t := g.prepared o a.lower.low.small
  have p₀ := (earlier_orderly e b).1
  have r₀ := prior_bundle (H:=H) (old:=old) (newer:=newer) e b
  obtain ⟨_,_,_,_,_,_,_,y⟩ := g.hot_renewed o a.lower.low.small iss h
  obtain ⟨_,k⟩ := y.joined.kept
  have p₁ := Reel.orderly k.taped y.joined.count
  have r₁ := Transit.sane k.taped y.joined.count
  have al' : Alike (prior n z x).2 (S₀).run.file.tape (fun i : Fin n =>
      (S₀).run.old n i ≠ (S₀).run.start n i) := by rw [changes_exact g];exact al
  have v₀ := t.buffered iss h al' r₀ p₀ p₁ r₁ a.update.move a.lines
  have l₀ := t.sized iss h al' r₀ p₀ p₁ r₁
  have k₀ := a.refresh.newBasis
  rw [← bb] at k₀
  exact ⟨v₀.old,v₀.new,v₀.units,a.lines,v₀.finish (pulls_full k₀),l₀⟩

end NR15.Shoal

