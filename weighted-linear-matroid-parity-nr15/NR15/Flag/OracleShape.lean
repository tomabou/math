import NR15.Flag.OracleSlots
import NR15.Flag.PayRenew

/-! Actual compact widths depend on current header dimensions alone.
They are independent of the dummy numerical tier parameter. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Oracle
open NR53 NR53.Branched NR53.Branched.Window NR53.Recovery
open NR53.Packing NR53.Ordinary NR53.Substitute.Pool
open NR53.Branched.Restitch
open NR53.Phys NR53.Front NR53.Skew NR53.Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F] {r p e : ℕ} {δ : ℝ}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r e} {S : Selection r} {J : Selection p}
  {y : Surface F} {i : IndexStack F} {u : Answer} {o : ℕ × ℕ × Bool}

theorem size (d : Documented A w L J S u y i) (b : Feasible A w L J S) :
    (rack (requestAt y.1 i r p u o).plan).r ≤ 5*y.1.1.1.1.1.2 := by
  obtain ⟨n,τ,C,s,q,v,k⟩ := d.shared
  obtain ⟨N,_,_,_,_,_,R,_,_,_,_,c⟩ := d.ready
  have g : N = n := c.length.symm.trans q.filed.length
  subst N
  obtain ⟨_,y₀⟩ := v.mask.sel
  subst S
  have sl : Front.sparse (startHubs R (start y.1 0).1.1) (solver y.1) :=
    ((neat c.stack.root.data).mp (d.sparse.at_start c.length)).slim
  obtain ⟨E,inj,_⟩ := c.posted b
  have a := assigned (s:=u) E c.pins.inject (Source.singles c)
    (fun j => by rw [← c.pins.slot];exact d.sparse.2 j) c.pins.slot
  have len := E.view.length
  subst n
  exact (Packing.dimensions (x:=solver y.1) E sl inj a.1).1

end NR15.Flag.Oracle

namespace NR15.Flag.Renew
open NR53 NR53.Branched NR53.Branched.Restart NR53.Phys NR53.Front
open NR53.Postorder NR53.Postorder.Split Pages.Compressed
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {t : Digit.Stage F}
  {s : Digit.Frame F} {u : Ordinary.Answer}

theorem Allowed.prices (a : Allowed t s u) (h : 0 < δ) :
    openTime (page t s u) ≤ time δ t s ∧ (t.pairs:ℝ) ≤ time δ t s := by
  have g := a.supported.ready.1
  have q := fieldsFit (by linarith : 2 ≤ 9/4+δ) g.1
  have y : pressTime δ (page t s u) ≤ time δ t s :=
    (after_room h g).1.trans (a.billing h).time
  have w := (open_bounds (page t s u)).1
  exact ⟨(le_add_of_nonneg_right (add_nonneg
      (zero_le_one.trans q.1) (zero_le_one.trans (price_min ..)))).trans y,
    (le_add_of_nonneg_of_le (zero_le_one.trans w)
      (le_add_of_le_of_nonneg q.2.1 (zero_le_one.trans (price_min ..)))).trans y⟩

end NR15.Flag.Renew

