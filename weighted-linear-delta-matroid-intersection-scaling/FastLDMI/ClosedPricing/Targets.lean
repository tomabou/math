import FastLDMI.ClosedPricing.Fresh

/-! The only two call sites of the weak price update. The action parameter is gone at both sites. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}
variable [DecidableEq V] [Field K] [DecidableEq K]

def restore (β : MM.Bank) (v : Axis V) (w : Tiny.Work V K)
    (σ : V → V) (owner : V → Option V) (g : V → V)
    (η : Target.Words V) (u : Target.Slots V) (b : ℕ) := do
  let X ← Pulse.ref w.extra
  let k ← Pulse.tab v (Target.stampCode g u)
  let p ← Pulse.tab v (Target.dueCode η u)
  let F ← Pulse.fill v v (Target.formsCode v η g u X)
  ClosedActions.call β v w σ owner k p F b

theorem restore_eq (β : MM.Bank) (v : Axis V) (w : Tiny.Work V K)
    (σ : V → V) (owner : V → Option V) (g : V → V)
    (η : Target.Words V) (u : Target.Slots V) (b : ℕ) :
    restore β v w σ owner g η u b =
      Target.restore (Gliding.Weak.program β) v w σ owner g η u b := by
  simp only [restore,Target.restore,ClosedActions.call_eq]

def contact (β : MM.Bank) (v : Axis V) (w : Tiny.Work V K)
    (σ : V → V) (owner : V → Option V) (g k τ : V → V)
    (ρ : RestorePrice.Move V) (s : ℕ) := do
  let x ← Pulse.ref w.output
  let q ← Pulse.ref x.q
  let X ← Pulse.ref w.links
  let r ← RestorePrice.assemble v g τ ρ q X
  let h ← Pulse.fst r
  let o ← Pulse.snd r
  let p ← Pulse.fst o
  let F ← Pulse.snd o
  let a ← Pulse.plus s s
  let b ← Pulse.plus a a
  contactCall β v w σ owner g k h p F b

theorem contact_eq (β : MM.Bank) (v : Axis V) (w : Tiny.Work V K)
    (σ : V → V) (owner : V → Option V) (g k τ : V → V)
    (ρ : RestorePrice.Move V) (s : ℕ) :
    contact β v w σ owner g k τ ρ s =
      RestorePrice.contact (Gliding.Weak.program β) v w σ owner g k τ ρ s := by
  simp only [contact,RestorePrice.contact,contactCall_eq]

end
end FastLDMI.ClosedPricing

/-! All three lists are paid in the original order. A non-leaf level first applies the contact move. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}
variable [DecidableEq V] [Field K] [DecidableEq K]

def settle (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (η : Target.Words V) (b : ℕ) (l : List V) (D : List (V × V))
    (w : Tiny.Work V K) := do
  let u ← Target.load v l D
  restore β v w σ owner g η u b

theorem settle_eq (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (η : Target.Words V) (b : ℕ) (l : List V) (D : List (V × V))
    (w : Tiny.Work V K) :
    settle β v σ owner g η b l D w =
      Target.settle (Gliding.Weak.program β) v σ owner g η b l D w := by
  simp only [settle,Target.settle,restore_eq]

def payAll (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (η : Target.Words V) (b : ℕ) (l : List V) (r : Target.Layout V)
    (w : Tiny.Work V K) := do
  let A ← Pulse.ref r.a
  let B ← Pulse.ref r.b
  let C ← Pulse.ref r.c
  let x ← settle β v σ owner g η b l A w
  let y ← settle β v σ owner g η b l B x
  settle β v σ owner g η b l C y

theorem payAll_eq (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (η : Target.Words V) (b : ℕ) (l : List V) (r : Target.Layout V)
    (w : Tiny.Work V K) :
    payAll β v σ owner g η b l r w =
      Target.payAll (Gliding.Weak.program β) v σ owner g η b l r w := by
  simp only [payAll,Target.payAll,settle_eq]

def restoreAll (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (η : Target.Words V) (X : Matrix V V K) (b : ℕ) (w : Tiny.Work V K) := do
  let o ← Target.prepare v σ g η X
  let a ← Pulse.fst o
  let l ← Pulse.snd o
  payAll β v σ owner g η b l a w

theorem restoreAll_eq (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (η : Target.Words V) (X : Matrix V V K) (b : ℕ) (w : Tiny.Work V K) :
    restoreAll β v σ owner g η X b w =
      Target.restoreAll (Gliding.Weak.program β) v σ owner g η X b w := by
  simp only [restoreAll,Target.restoreAll,payAll_eq]

def level (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g k τ : V → V) (ρ : RestorePrice.Move V) (η : Target.Words V)
    (X : Matrix V V K) (s : ℕ) (w : Tiny.Work V K) := do
  let b ← Target.width s
  let w' ← contact β v w σ owner g k τ ρ s
  restoreAll β v σ owner k η X b w'

theorem level_eq (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g k τ : V → V) (ρ : RestorePrice.Move V) (η : Target.Words V)
    (X : Matrix V V K) (s : ℕ) (w : Tiny.Work V K) :
    level β v σ owner g k τ ρ η X s w =
      Target.level (Gliding.Weak.program β) v σ owner g k τ ρ η X s w := by
  simp only [level,Target.level,contact_eq,restoreAll_eq]

end
end FastLDMI.ClosedPricing
