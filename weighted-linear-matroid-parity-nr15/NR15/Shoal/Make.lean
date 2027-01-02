import NR15.Shoal.Material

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

open Ridge
set_option maxHeartbeats 1450000 in
theorem material (e : Challenge τ A c L J l v d old newer labels b o z x K M)
    (r : Valid (source τ z x old newer P k) m y u)
    (g : Sizes P W H) (d₀ : P.2.1 = d)
    (h : finished (source τ z x old newer P k) u)
    (w₀ : Thick (Meter.system u)) (issuer : Issuer F) (sol : HotSolves solver) :
    ∃ B ν G D, Material τ A c L J l (floor d y) x (batch n d p H v old newer (floor d y) x)
      labels solver (source τ z x old newer P k) W u B ν G D := by
  let z' := floor d y
  let s := batch n d p H v old newer z' x
  let X := source τ z x old newer P k
  obtain ⟨B,h₀⟩ := cut e r g d₀ h
  have a := h₀.showAt
  have j := h₀.desk
  have t : Books z (currentPin n z') (piles n z') := by
    rw [show currentPin n z' = u.owner from a.owner,show piles n z' = u.pile from a.pile]
    exact r.state.paid
  have y₀ := a.equate e.rows
  obtain ⟨v₀,q₀⟩ := prior_clean a t j y₀ w₀
  have z₀ := before_change a.width a.proper j.roots j.separate j.leaf j.side j.physical e.holds e.twin
  rw [v₀,Gauge.relabel_one] at z₀
  obtain ⟨dut,sm,ν,G,D,ta,ref,ln,ins,up,out⟩ :=
    h₀.low.at_cut a.width a.rows e.bound a.proper j.roots j.separate j.leaf j.side j.physical
      e.holds e.twin e.label e.observe issuer sol rfl rfl
  rw [z₀] at ref
  rw [a.owner] at ins
  obtain ⟨_,_,_,_,br,_⟩ := h₀.low.board
  have side : shade n z = rowBits n d := by rw [row_bits,e.rows]
  have trueSide := y₀.trans side
  have orig : s.run.old n = leafPrice n X.start := q₀.trans e.leaf
  refine ⟨B,ν,G,D,h₀,dut,sm,ta,ref,ln,ins,up,
    common ta up br e.observe rfl rfl side orig,?_⟩
  intro R Z
  obtain ⟨ca,ro,win,ba⟩ := out R Z
  rw [a.owner,a.price,a.pile] at ca
  rw [a.price] at win
  rw [a.price,a.owner] at ba
  exact ⟨ca,ro,win,fun i j f => (ba _ _ f).trans (add_le_add le_rfl (pressure br rfl i)),
    h₀.low.repair_measure j.roots j.separate e.bound trueSide e.label e.observe issuer sol R Z⟩


end NR15.Shoal
