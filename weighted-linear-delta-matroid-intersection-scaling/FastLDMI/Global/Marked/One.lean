import FastLDMI.Global.Marked.Attempt

/-! # Costed lift of a search result to one saturated physical pivot -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

variable [DecidableEq K] {c : Controller T I K} {x x' : Packet T I K}
  {k j l p z : ℕ} {w : MM.Kernels} {s : Ask T I K} {τ₁ : ℕ} {C : Cargo T I K}

def Shot (data : Data T I) (y : Numeric.Face T I K) (q : Cap)
    (z : Numeric.Face T I K) (g k : ℕ) : Prop :=
  (g = 0 ∧ k = 0 ∧ y.chart.stopped ∧ z = y) ∨
  ∃ t d A, y.chart.Step t d A ∧ y.chart.saturated t d ∧
    t.card = 2*g ∧ 0 < g ∧ g ≤ q.goal ∧
    (g < q.goal → y.chart.exhaustedAt t d (Chart.capBound data q)) ∧
    k = d.card ∧ z = y.markedPivot A t d

private theorem miss_bound {u₀ : ℕ} (a : j ≤ fee) (b : 500 ≤ fee) (h : 0 < M)
    (x : k ≤ j*(M*q.root)) :
    38+k+u₀ ≤ u₀ + 6*fee*Doubling.allowance M q 0 0 := by
  have := Nat.le_mul_of_pos_right fee (Nat.mul_pos h q.pos)
  have := Nat.mul_le_mul_right (M*q.root) a
  simp only [Doubling.allowance,Nat.mul_zero,Nat.add_zero,Nat.mul_assoc 6]
  omega

private theorem hit_bound {u₀ u₁ : ℕ} (a : j ≤ fee) (b : 500 ≤ fee) (h : 0 < M)
    (x : k ≤ j*(M*q.root+n+l)) (y : p+u₁ ≤ u₀ + 4*fee*(M+n+l)) (e : n = 2*g) :
    51+k+p+u₁ ≤ u₀ + 6*fee*Doubling.allowance M q g l := by
  have r := Nat.le_mul_of_pos_right M q.pos
  have := Nat.mul_le_mul_left fee (show M+n+l ≤ M*q.root+n+l by omega)
  have := Nat.le_mul_of_pos_right fee (show 0 < M*q.root+n+l by omega)
  have := Nat.mul_le_mul_right (M*q.root+n+l) a
  rw [Nat.mul_assoc 4] at y
  rw [Nat.mul_assoc 6,Doubling.allowance,← e,Nat.add_right_comm (M*q.root) l n]
  omega

theorem Budget.one (h : Budget c data N R τ τ₁ fee) (r : Ready data.M R A α B D y X L)
    (cache : c.side.resident y.chart X C)
    (seen : Chart.Seen y.marks y.origin) (strict : ∀ e, y.chart.tight ∅ e → e = ∅)
    (size : q.goal ≤ data.M^2) :
    ∃ y' Y J C' g k p,
      attempt c α (ship y X L C,q.goal,Chart.capBound data q) (ship y' Y J C',g) p ∧
      Shot data y q y' g k ∧ Ready data.M R A α B D y' Y J ∧
      c.side.resident y'.chart Y C' ∧
      Global.Shift data.M X Y 0 ∧
      p + funds c.side data.M R (τ+τ₁) Y C' ≤ funds c.side data.M R (τ+τ₁) X C +
        6*fee*Doubling.allowance data.M q g k := by
  have b : 500 ≤ fee := by have := h.positive; have := h.enough; omega
  obtain ⟨j,a,f⟩ := h.search
  rcases f.one r.prepared cache strict q size with ⟨⟨k,v,x⟩,e⟩ |
    ⟨t,d,g,⟨k,v,x⟩,t₀,s,gain,pos,small,short⟩
  · exact ⟨y,X,L,C,0,0,_,miss v,.inl ⟨rfl,rfl,e,rfl⟩,r,cache,Meter.Shift.refl _ _,
      miss_bound a b data.large x⟩
  obtain ⟨A',Y,J,C',z,m,k',u,l,p⟩ := h.exchange r cache seen strict t₀ s (by omega)
  have w := hit (x:=ship y X L C) (α:=α) (c:=c) (b:=(q.goal,Chart.capBound data q))
    (t:=t) (d:=d) (g:=g) v
  dsimp only at w
  rw [m] at w
  exact ⟨_,_,_,_,_,d.card,_,w,.inr ⟨t,d,A',z,s,gain,pos,small,short,rfl,rfl⟩,
    u,k',l,hit_bound a b data.large x p gain⟩

end
end FastLDMI.Global.Marked
