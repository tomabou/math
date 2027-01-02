import NR15.Tier.TlLedger
import NR15.Tier.SrSeen
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical

open NR53.Phys.Uncut NR15.Small.Screen
variable {F : Type} [Field F] [DecidableEq F] {n a k : ℕ}
  {x : Library F} {z : Cabinet F} {v : Dual.View F}

abbrev Box (F : Type) := (Packet F × Library F) × (Grid F × Grid F) × ℕ × Grid F

def pack (x : Library F) (v : Dual.View F) : Box F :=
  ((v.1.1.1.1,x),(v.1.1.2,v.2.1),v.1.2)

def expand (b : Box F) : Small.Screen.Bundle F :=
  (((b.1.1,showAll b.1.2),b.2.1.1),b.2.2)

def step (b : Box F) : Box F :=
  let m := expand b
  let u := update m
  ((u.1.1.1,renewed b.1.2 u.1.1.2),
    (u.1.2,advance m.1.1 (NR15.Small.Screen.read m.1) b.2.1.2),u.2)

structure Stored (n a : ℕ) (x : Library F) (z : Cabinet F) : Prop where
  good : Good n a x z.2
  size : cols z = n
  depth : ∀ i, TrueDepth (z.2 i)
  bound : ∀ i, n ≤ i → z.2 i = blankPile F

theorem Stored.faces (u : Stored n a x z) : Faces (showAll x) (thin z).2 :=
  u.good.faces u.depth u.bound

theorem Stored.visible (u : Stored n a x z)
    (t : v.1.1.1 = thin z) :
    NR15.Small.Screen.read (expand (pack x v)).1 = NR15.Small.Screen.read v.1.1 := by
  change NR15.Small.Screen.read ((v.1.1.1.1,showAll x),v.1.1.2) =
    NR15.Small.Screen.read (v.1.1.1,v.1.1.2)
  rw [t,u.faces.scan]

theorem Stored.renew (u : Stored n a x z) (t : v.1.1.1 = thin z) :
    step (pack x v) = pack (step (pack x v)).1.2 (Dual.renew v) := by
  have a := u.faces.round (fun j => (show TrueDepth (thinPile (z.2 j)) from
    ⟨(u.depth j).head,(u.depth j).below⟩))
  dsimp only [step,pack,Dual.renew,update,pulse,rowPass]
  simp only [show expand ((v.1.1.1.1,x),(v.1.1.2,v.2.1),v.1.2) = expand (pack x v) from rfl,
    u.visible t]
  generalize NR15.Small.Screen.read v.1.1 = c
  dsimp only [expand,pack]
  rw [t,a,u.faces.step,u.faces.step,u.faces.trial]

theorem Stored.ledger (u : Stored n a x z) (t : v.1.1.1 = thin z)
    (m : NR15.Small.Screen.read v.1.1 = nextCmd z) :
    Good n a (step (pack x v)).1.2 (hopBack z).2 := by
  change Good n a (renewed x
    (NR15.Small.Screen.round (expand (pack x v)).1.1
      (NR15.Small.Screen.read (expand (pack x v)).1)).2) _
  rw [u.visible t,m]
  dsimp only [expand,pack]
  rw [t]
  exact u.good.renewed u.depth u.bound u.size

end NR15.Chamber.Vault

