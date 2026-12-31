import Rank2.Begin.Contract
import Rank2.Reduce.Speed
import Rank2.Reach.Speed

/-! Collect uniform constants for all dimensions. Only the cost of
a single label sort varies below with m and d. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open Polynomial History
variable {d n p m k w h q b t E j : ℕ} {δ ε : ℝ}


structure Pack where
  label : ℝ
  read : ℝ
  update : ℝ
  solve : ℕ
  G : ℕ
  labels : ℕ[X]
  query : ℕ[X]
  ledger : ℕ[X]
  point : ℕ[X]
  align : ℕ[X]

def Pack.amount (c : Pack) (q : ℕ) := c.solve * Reach.dim q ^ 3

structure Available (c : Pack) (a : Gear d m k) (δ : ℝ) (w : ℕ) : Prop where
  pos : 0 < k
  label : Fast.LabelsOK a.cycle.pass.label w c.labels
  price : (w:ℝ) ≤ c.label * (width (2*m):ℝ)^(1+δ)
  read : Square.Certified a.cycle.pass.read c.read (1/2) c.query
  solve : Reach.Fits a.cycle.pass.solve (c.amount (k^2)) c.G c.point c.align
  update : Square.Certified a.cycle.update c.update δ c.ledger
  finalRead : Square.Certified a.read c.read (1/2) c.query
  finalSolve : Reach.Fits a.solve (c.amount (slots k)) c.G c.point c.align

structure Factory (c : Pack) (δ : ℝ) (l : ℕ) : Prop where
  positive : 0 < c.label ∧ 0 < c.read ∧ 0 < c.update
  label : ∀ d n, l ≤ d → ∃ (q : Fast.Labels d n) (w : ℕ),
    Fast.LabelsOK q w c.labels ∧ (w:ℝ) ≤ c.label*(width n:ℝ)^(1+δ)
  read : ∀ d n, l*width n^2 ≤ d → ∃ q : Square.Routine d n 1,
    Square.Certified q c.read (1/2) c.query
  solve : ∀ d n, l*width n^2 ≤ d → ∃ q : Reach.Tools d n,
    Reach.Fits q (c.amount n) c.G c.point c.align
  update : ∀ d n, l*width n^2 ≤ d → ∃ q : Square.Routine d n 2,
    Square.Certified q c.update δ c.ledger

theorem factory (hδ : 0 < δ) (st : ∀ η : ℝ, 0 < η → Forest.Station.Speed η)
    (hw : Stage.Warm (1/2)) : ∃ c l, Factory c δ l := by
  obtain ⟨L,A,P,hA,ha⟩ := Fast.labels hδ
  have hs := fun η (hη : 0 < η) => Square.routines (Square.speed hη (st η hη))
  obtain ⟨M,D,Q,hD,hd⟩ := hs (1/2) (by norm_num)
  obtain ⟨N,H,R,hH,hh⟩ := hs δ hδ
  obtain ⟨T,C,G,U,V,hs⟩ := Reach.kits hw
  refine ⟨⟨A,D,H,C,G,P,Q,R,U,V⟩,L+M+N+T,⟨hA,hD,hH⟩,?_,?_,?_,?_⟩
  · exact fun d n hn => ha d n (by omega)
  · intro d n hn
    exact hd d n 1 ((Nat.mul_le_mul_right _ (by omega : M ≤ L+M+N+T)).trans hn)
      (by unfold width;omega)
  · intro d n hn
    exact hs d n ((Nat.mul_le_mul_right _ (by omega : T ≤ L+M+N+T)).trans hn)
  intro d n hn
  exact hh d n 2 ((Nat.mul_le_mul_right _ (by omega : N ≤ L+M+N+T)).trans hn)
    (by unfold width;omega)

end Rank2.Local.Improve

