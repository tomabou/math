import FastLDMI.Audit.History.Width
import FastLDMI.Audit.History.Scalars

/-! # Common bit bound on paid loads and scalar operands -/

namespace FastLDMI.Audit.History
open Scaling Numeric Global Signed CallTree

variable {n d N W R D : ℕ} {K : Type} [Field K] [DecidableEq K]
    {m i : ℕ} {p : Global.Bank m i K} {l : List (Page p)}
    {j : Page p} {a : Dual.Limits}

/-- Bound all five numerical fields of a frame by the same quantity. -/
structure Small (a : Dual.Limits) (b : ℕ) : Prop where
  fee : a.unit ≤ (b : ℤ)
  length : a.length ≤ b
  start : a.dual ≤ b
  price : a.top ≤ (b : ℤ)
  shift : a.step ≤ (b : ℤ)

theorem collapse (s : n ≤ d) (f : feeCap n W + 1 ≤ R) :
    R ≤ coefficient d * R ∧ shiftBound n W R ≤ coefficient d * R := by
  have a := Nat.mul_le_mul_left n (show feeCap n W ≤ R by omega)
  have b := Nat.mul_le_mul_right R s
  unfold coefficient shiftBound priceBound restored roofBound branches budget
  rw [Nat.mul_add n,Nat.add_mul,Nat.mul_assoc]
  omega

theorem estimate (e : Estimate n W R a) (u : R ≤ D)
    (v : shiftBound n W R ≤ D) (f : feeCap n W + 1 ≤ R) : Small a D := by
  obtain ⟨unit,len,seed,price,shift⟩ := e
  unfold shiftBound at v shift
  unfold priceBound at v shift price
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem Checked.uniform (e : Checked p W l)
    (h : 0 < p.n) (s : p.n ≤ d) (b : j ∈ l) :
    let bound := diameter d W (displacement l)
    Box (cells j.start.raw) bound ∧ Box (cells j.last.raw) bound ∧
    Seen rawPrices (itinerary j) bound ∧ Small j.limits bound := by
  have h₁ := e.bound j b
  have f : feeCap p.n W + 1 ≤ ceiling p W l := by
    apply Nat.le_trans _ (small p.n W (horizon p.n W+1) 0 (displacement l))
    omega
  obtain ⟨z₁,z₂⟩ := collapse s f
  have z := Nat.mul_le_mul_left (coefficient d) (dimension_bound h s W l)
  have a := z₁.trans z
  refine ⟨mono h₁.installed a,mono h₁.final a,?_,estimate h₁.estimate a (z₂.trans z) f⟩
  intro c r
  obtain ⟨v,w,rfl⟩ := List.mem_map.mp r
  exact (h₁.seen.mono a) v w

end FastLDMI.Audit.History
