import NR53.RecoveryBound

/-! Proof data for one invocation. Different inputs may have different finite coordinate and branch types, while the code acts uniformly on ordinary scalar arrays. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Contacts Substitute Branch
variable {F : Type} [Field F] {δ : ℝ}

structure Region where
  I : Type
  H : Type
  [i : Fintype I]
  [h : Fintype H]
  [u : DecidableEq I]
  [v : DecidableEq H]
  M : Finset I
  S : H → Finset I
  Y : H → Finset I
  x : H
  cuts : Cuts S Y M
  small : Fintype.card H ≤ 12*mass M

attribute [instance] Region.i Region.h Region.u Region.v

namespace Region
variable (z : Region)

def m := mass z.M
def N := width z.I
def a := (heavy z.M z.Y z.x).card
def c := (light z.M z.S z.Y z.x).card
def d := (fringe z.S z.Y z.x).card
def level := height z.M z.S z.x
def mid := gate z.M z.S z.x
def cost (δ : ℝ) := unitPrice δ z.M z.S z.Y z.x
def own (δ : ℝ) := 8000*z.cost δ
def time (δ : ℝ) := fund z.S (deposit δ z.M z.S z.Y) z.x

def request {U V : Type} (δ : ℝ) (u : U) (v : V) : Request U V :=
  ⟨u,v,z.level,z.time δ⟩

theorem shape : Box z.a z.c z.d z.m z.N := box z.M z.S z.Y z.x

theorem localBox : Box z.a z.c z.d (rowMass z.M z.S z.Y z.x) z.N :=
  inside_box z.M z.S z.Y z.x

theorem pos (h : 0 < δ) : 1 ≤ z.cost δ := one_unit h z.M z.S z.Y z.x

theorem own_pos (h : 0 < δ) : 1 ≤ z.own δ := by
  unfold own
  linarith [z.pos h]

theorem time_pos (h : 0 < δ) : 1 ≤ z.time δ :=
  (deposit_one h z.M z.S z.Y z.x).trans (covers (S:=z.S)
    (fun y => zero_le_one.trans (deposit_one h z.M z.S z.Y y)) z.x)

theorem bound (h : 0 < δ) : z.time δ ≤ constantFor δ * target δ z.m z.N :=
  cap h z.cuts z.small z.x

theorem subtree (h : 0 < δ) (n : (below z.S z.x).card ≤ 12 * mass (rows z.M z.S z.x)) :
    z.time δ ≤ constantFor δ * target δ (mass (rows z.M z.S z.x)) z.N :=
  (subtotal h z.cuts z.x n).trans (global_bound h (mass_pos _))

theorem depth : z.level < fuel z.m := enough z.M z.S z.x z.small

theorem inner {n : ℕ} (w : n ≤ 4*(z.c+1)) :
    z.mid + 1 + Nat.clog 2 n < z.level := by
  have := z.shape.light
  exact rank z.M z.S z.x (show n ≤ 8*z.m by omega)

theorem pass (h : 0 < δ) {x : Force.Heavy F} (p : Prefix z.a z.c z.d z.N x) :
    Force.Heavy.bill δ x ≤ z.own δ := by
  have e : Force.Heavy.bill δ x ≤ 6480*z.cost δ := p.bound h z.localBox
  unfold own
  linarith [z.pos h]

end Region

end NR53.Recovery
