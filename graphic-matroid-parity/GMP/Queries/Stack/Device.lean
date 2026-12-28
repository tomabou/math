import GMP.Queries.Stack.Delta
import GMP.Queries.Stack.Cycle
import GMP.Queries.Stack.Reserve
import GMP.Queries.Stack.Search

/-!
# The recursive device constructor

The number of layers and the template arities are static.
All bounds and environment-dependent decisions are computed
by the supplied routines.
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Node Guide Active)
open Keys (Bit)

structure Code (A Z Y : Type) (a d : ℕ) where
  blank : A
  test : Anchor.Test a d A Y
  header : Header Z
  supply : Supply A Z d
  cuts : Generate Z
  read : Reader Z (Item A)
  boundary : Selector Z
  shift : Z → Run Z

variable {A Z Y S I : Type} {a d : ℕ} {D : Code A Z Y a d}
  {H : Device (Item A) S Z I} {rate : ℕ → ℕ}

structure Verified (D : Code A Z Y a d) (rate : ℕ → ℕ) : Prop where
  scalar : Scalar Bit A
  works : Works (viewTest D.test) rate
  header : Checked Bit D.header
  supply : Checked Bit D.supply
  cuts : Checked Bit D.cuts
  read : Checked Bit D.read
  boundary : Checked Bit D.boundary
  shift : Checked Bit D.shift

def attach (D : Code A Z Y a d) (H : Device (Item A) S Z I) :
    Device (Item A) (Layer a d A S) Z (Y × I) :=
  let enter := beginLayer D.blank a d D.test D.supply H.wake
  let leave := endLayer D.blank a d D.test H.retire
  let step := Stack.keep (Item A) (delta D.blank a d D.test H.update D.cuts H.advance)
  ⟨prepare D.blank a d D.test D.header H,enter,leave,
    Stack.both (drive D.blank a d D.test H.update),
    Stack.lookup (Anchor.ask D.blank a d D.test D.read H.ask),
    switch D.boundary (renew leave D.shift enter) step⟩

theorem Verified.attach (v : Verified D rate) (h : CheckedDevice H) :
    CheckedDevice (Stack.attach D H) := by
  have enter := begin_checked v.scalar v.works v.supply h.wake D.blank
  have leave := end_checked v.scalar v.works h.retire D.blank
  exact ⟨prepare_checked v.scalar v.works v.header h _,enter,leave,
    both_checked (.pair .index v.scalar) (drive_checked v.scalar v.works _ h.update),
    lookup_checked (Anchor.ask_checked v.scalar v.works _ v.read h.ask),
    switch_checked v.boundary (renew_checked leave v.shift enter)
      (keep_checked _ (delta_checked v.scalar v.works h.update v.cuts h.advance D.blank))⟩

structure Terms where
  header : ℕ
  supply : Fee
  inspect : ℕ
  branch : ℕ
  factor : ℕ
  unit : ℕ
  bypass : ℕ

def Terms.budget (k : Terms) := k.branch*k.unit

def costs (E : Bridge.Config) (a d r : ℕ) (k : Terms) (b : Bill) : Bill :=
  ⟨initial E a k.header b.reserve r,
    startFee E a d r k.factor k.unit k.supply b.wake,
    stopFee E a r b.retire,
    Bridge.debit a r b.update k.bypass+22,
    Bridge.queryCost a r k.inspect b.ask⟩

def status (D : Code A Z Y a d) (E : Bridge.Config) (g : Guide A d)
    (k : Terms) (r : ℕ) (h : Status (Item A) S) : Status (Item A) (Layer a d A S) :=
  ⟨E.M,dormant E D.test h.dormant,Active E D.test g k.budget k.bypass h.on,
    costs E a d r k h.cost⟩

end GMP.Queries.Stack
