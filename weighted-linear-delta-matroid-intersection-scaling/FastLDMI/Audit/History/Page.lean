import FastLDMI.Audit.History.Command
import FastLDMI.Audit.History.Mount

/-!
# A single page of the price history

Both the numerical certificate and the physical log have exactly
the same start, end and time. They are uniquely determined once
the limits and the physical input are fixed.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code
  Global Tier.Install Tier.Service Tier.Tail

set_option synthInstance.maxSize 1500

variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {p : Global.Bank m i K} {v : Vouchers} {k : Global.Prices}
    {b c : Fin i → ℤ} {P : Entry.Canopy (Fin m) (Fin i) K}
    {y : Dual.Result m i (Global.Slot m i K)}
    {h : 0 < m} {W t : ℕ}

open Signed CallTree
variable {A : Dual.Instance i K} {R N : ℕ}
    {x : ChartNode m i (Global.Slot m i K)}

abbrev root (x : ChartNode m i (Global.Slot m i K)) := x.raw.raw.mem.snap.tree

abbrev cells (s : Global.Slot m i K) := s.raw.mem.snap.tree.q

structure Page (p : Global.Bank m i K) where
  start : ChartNode m i (Global.Slot m i K)
  last : ChartNode m i (Global.Slot m i K)
  limits : Dual.Limits
  log : CallTree.Log (engine p)
  path : CallTree.Digit (engine p) start last log
  proof : Dual.DigitRun limits (engine p) start last (tally log)

noncomputable def drift (j : Page p) :=
  variation cells (commands j.log)

def Issued (j : Page p) (h : 0 < m) (l : Dual.Limits)
    (x : ChartNode m i (Global.Slot m i K))
    (y : Dual.Result m i (Global.Slot m i K)) (t : ℕ) : Prop :=
  j.limits = l ∧ j.start = x ∧ j.last = y.2 ∧
    ∃ q, (programs h p).read y.2.raw y.1 q ∧
      t = (tally j.log).total + ((Clock.fields 1 1 0).basic + q + 2 + 4 + 1) + 1

theorem issue_iff {l : Dual.Limits} :
    Dual.Post l (engine p) (programs h p) x y t ↔
      ∃ j : Page p, Issued j h l x y t := by
  constructor
  · rintro ⟨a,q,r,u,rfl⟩
    obtain ⟨s,path,rfl⟩ := CallTree.Digit.exists r.run
    exact ⟨⟨x,y.2,l,s,path,r⟩,rfl,rfl,rfl,q,u,rfl⟩
  rintro ⟨j,rfl,rfl,e,q,u,rfl⟩
  exact ⟨_,q,by rw [← e]; exact j.proof,u,rfl⟩

theorem unique (b : Covered p v k) {j g : Page p}
    (s : j.start = g.start) (l : j.limits = g.limits) : j = g := by
  cases j with
  | mk x u L a p =>
    cases g with
    | mk y z M c q =>
      dsimp only at s l
      subst y M
      obtain ⟨rfl,rfl⟩ := p.unique b.det q
      rfl

omit [Field K] [DecidableEq K] in
theorem debtor (x : ChartNode m i (Global.Slot m i K))
    (q : Box (cells x.raw) R) : debt (root x) ≤ R := by
  apply Finset.sup_le
  intro j _
  have u := abs_le.mp (q (inr j))
  change (-(cells x.raw (inr j))).toNat ≤ R
  omega

structure Holds (W R : ℕ) (j : Page p) : Prop where
  installed : Box (cells j.start.raw) R
  final : Box (cells j.last.raw) R
  seen : Seen cells (commands j.log) R
  estimate : Estimate p.n W R j.limits

structure Admitted (W R : ℕ) (j : Page p) : Prop where
  estimate : ∀ S, R ≤ S → Estimate p.n W S j.limits
  mount : Box (cells j.start.raw) (amount p.n W R)

theorem during {T : ℕ} {j : Page p} (a : Admitted W R j)
    (e : R ≤ T) (b : amount p.n W R + drift j ≤ T) : Holds W T j := by
  obtain ⟨f,m⟩ := transcript j.path (q:=cells) a.mount
  exact ⟨History.mono a.mount ((Nat.le_add_right _ _).trans b),History.mono f b,m.mono b,
    a.estimate _ e⟩

theorem forward {j : Page p} (a : Admitted W R j) :
    debt (root j.last) ≤ amount p.n W R + drift j :=
  debtor _ (transcript j.path (q:=cells) a.mount).1

end FastLDMI.Audit.History
