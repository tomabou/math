import NR15.Root.HighExchange

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}


structure Cell (H : Kit F) where
  body : Body F
  s : H.X

namespace Cell
variable (u : Cell H)
def code := (u.body.code,u.s)
def credit (δ : ℝ) (k : ℕ) :=
  u.body.credit δ k + H.credit (size u.body.t) u.body.d u.s
def Stable (c : ℕ) :=
  u.body.Valid c ∧ H.invariant (size u.body.t) u.body.d u.s
def install (H : Kit F) (v : Body F) : Cell H :=
  ⟨v,H.start (size v.t) v.d v.K⟩

variable (m : Move u.body Y)
def remove := H.drop (size u.body.t) m.a u.body.K m.w.K u.s
def send := m.response (u.remove m)
def next : Cell H :=
  ⟨m.w,H.grow (size u.body.t) m.a u.body.K m.w.K u.s (u.send m)⟩
def spent := H.spent (size u.body.t) m.a u.body.K m.w.K u.s
def work := H.used (size u.body.t) m.a u.body.K m.w.K u.s (u.send m)
def fee := m.before + u.spent m + m.after (u.remove m) + u.work m

theorem good (e : u.Stable c) (q : m.Valid c) :
    Epoch.ready H c (size u.body.t) m.a u.body.K m.w.K u.s := by
  refine ⟨e.1.point,?_,q.change,e.2⟩
  rw [← q.stage]
  exact q.out.point

theorem service (d : Program H δ c) (e : u.Stable c) (q : m.Valid c)
    (y : m.Bill δ k l H.k b) :
    fresh H (size u.body.t) m.a u.body.K m.w.K u.s (u.send m) :=
  (y.update _ _ (d.remove _ _ _ _ _ (u.good m e q)).2).1

theorem maintenance (d : Program H δ c) (e : u.Stable c) (q : m.Valid c)
    (y : m.Bill δ k l H.k b) :
    (u.next m).Stable c ∧
    (1 ≤ m.before ∧ 1 ≤ u.spent m ∧ 1 ≤ m.after (u.remove m) ∧ 1 ≤ u.work m) ∧
    u.fee m + (u.next m).credit δ k ≤ u.credit δ k + allowance δ l u.body.t b := by
  have g := u.good m e q
  obtain ⟨r,h⟩ := d.remove _ _ _ _ _ g
  obtain ⟨a,w,z⟩ := d.append _ _ _ _ _ _ g (u.service m d e q y)
  obtain ⟨_,i,o⟩ := y.update _ _ h
  change u.spent m + u.work m + H.credit (size u.body.t) m.w.d (u.next m).s ≤ _ at z
  change _ + m.after (u.remove m) + _ + _ ≤ _ at o
  refine ⟨⟨q.out,?_⟩,⟨y.before,r,i,a⟩,?_⟩
  · change H.invariant (size m.w.t) m.w.d _
    rw [q.stage]
    exact w
  change _ + (m.w.credit δ k + H.credit (size m.w.t) m.w.d (u.next m).s) ≤ _
  rw [q.stage,fee,credit]
  linarith only [o,z]

end Cell
end NR15.Root.High
