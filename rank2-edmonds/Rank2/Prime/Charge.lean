import Rank2.Prime.Provision

/-! One tariff step is polynomial in the input height. Uniform asymptotics of the composed tariffs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Provision
open Numeric.Flash Polynomial
open Star.Scout (seekW probeW probeH)
variable {d m : ℕ} {P Q R : ℕ[X]} {ε s D : ℝ} {need : Bool}

def rate (m u v w : ℕ) :=
  area m * allowance + seekW m allowance u + probeW m allowance u + v + time m w
def step (d m : ℕ) (P Q R : ℕ[X]) (h : ℕ) :=
  Atomic.roof allowance h + probeH m h (Atomic.roof allowance h) P +
    Q.eval (h+d+m) + peak m h R
def price (d m : ℕ) (P Q R : ℕ[X]) (u v w : ℕ) : Tariff m where
  time := rate m u v w
  raise := step d m P Q R
  work := by unfold rate; omega
  bits h := by unfold step; omega

variable {α : Type} {N M U V G H L : α → ℕ}

theorem rate_bound (hs : 2 ≤ s) (hu : Growth M s U) (hv : Growth M s V) (hw : Growth M s G) :
    Growth M s (fun a => rate (M a) (U a) (V a) (G a)) := by
  have h₂ := Star.pairs M
  have h₁ := Growth.one M
  have h₃ := ((h₂.add (h₁.lift (by norm_num))).plus (by norm_num) 1).right allowance
  have h₄ := (h₁.mul (h₁.right 5)).lift (by linarith : 1+1 ≤ s)
  have h₅ := ((h₄.right (fee+2)).add hw).add ((Star.area M unitW).lift hs)
  exact ((((h₃.lift hs).add (Star.seek_growth hs allowance hu)).add
    (Star.probe_growth hs allowance hu)).add hv).add h₅

theorem step_bound (P Q R : ℕ[X]) (pd : Poly L N) (pm : Poly L M) (ph : Poly L H) :
    Poly L (fun a => step (N a) (M a) P Q R (H a)) := by
  have hp := ph.staticPart allowance
  have pt := (Poly.const _ 2).mul (pm.mul pm)
  have ha := (hp.envelope (ph.envelope hp)).envelope (Poly.eval P ((ph.add pt).add hp))
  have hb := Poly.eval Q ((ph.add pd).add pm)
  have hn := pm.mul (pm.mul (Poly.const _ 5))
  have he := ph.staticPart 128
  have hi := he.envelope (he.staticPart vectorW)
  have hh := (ph.envelope hi).envelope (Poly.eval R ((ph.add hn).add hi))
  have hl := ph.envelope (he.envelope (he.staticPart (cap out)))
  exact ((hp.add ha).add hb).add (hh.envelope hl)

theorem iter_bound (P Q R : ℕ[X]) (pd : Poly L N) (pm : Poly L M) (ph : Poly L H) (n : ℕ) :
    Poly L (fun a => (step (N a) (M a) P Q R)^[n] (H a)) := by
  induction n with
  | zero => exact ph
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact step_bound P Q R pd pm ih

theorem bits (P Q R : ℕ[X]) (n : ℕ) :
    ∃ J : ℕ[X], ∀ d m h u v w, (price d m P Q R u v w).horizon n h ≤ J.eval (h+d+m) := by
  let L := fun a : ℕ × ℕ × ℕ => a.1+a.2.1+a.2.2
  have ph : Poly L (fun a => a.1) := Poly.basic (fun _ => by unfold L;omega)
  have pd : Poly L (fun a => a.2.1) := Poly.basic (fun _ => by unfold L;omega)
  have pm : Poly L (fun a => a.2.2) := Poly.basic (fun _ => by unfold L;omega)
  obtain ⟨J,hJ⟩ := iter_bound P Q R pd pm ph n
  exact ⟨J,fun d m h _ _ _ => hJ (h,d,m)⟩

structure Ledger (need : Bool) (ε A B C : ℝ) where
  m : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  base : (u:ℝ) ≤ A*(width m:ℝ)^(9/4+ε)
  weight : (v:ℝ) ≤ B*(width m:ℝ)^(Star.exponent need ε)
  move : (w:ℝ) ≤ C*(width m:ℝ)^((9:ℝ)/4)

theorem totals {A B C : ℝ} (need : Bool) (hε : 0 < ε) (ha : 0 < A) (hb : 0 < B)
    (hc : 0 < C) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ a : Ledger need ε A B C,
      ((n * rate a.m a.u a.v a.w : ℕ) : ℝ) ≤ D*(width a.m:ℝ)^(Star.exponent need ε) := by
  let M := fun a : Ledger need ε A B C => a.m
  have hl := Star.exponent_lb need ε
  have hu : Growth M (9/4+ε) Ledger.u := ⟨A,ha,fun a => a.base⟩
  have hv : Growth M (Star.exponent need ε) Ledger.v := ⟨B,hb,fun a => a.weight⟩
  have hw : Growth M (9/4) Ledger.w := ⟨C,hc,fun a => a.move⟩
  exact (rate_bound (by linarith) (hu.lift hl) hv (hw.lift (by linarith))).left n

end Provision

end Rank2.Prime
