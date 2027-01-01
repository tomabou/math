import FastLDMI.Platter.Room

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {F : Chart T I K} {X : Store (Axes T I) K}
    {L A : Square T I K} {x : Bed (Axes T I) K} {H D : Finset (Axes T I)}
    {Y Y₀ : Badge.Info (Axes T I) K} {z : Axes T I → Spoke.Cell (Axes T I) K}
    {N M R γ b c t n f g w a₀ m : ℕ} {ε C : ℝ}
    {d : Plan ε (Axes T I) K} {q : Cap} {h : Compressed.Catalog}
    {s : Surface (plant F) All x L}
    {tt : Axis T} {ii : Axis I} {ll : Axis (Axes T I)}

open Blocking.Tree
def base (γ : ℕ) := 100000+200*γ

private theorem overhead {x y z : ℕ} (a : x ≤ N) (b : y ≤ N) (e : z+2 ≤ N) (γ : ℕ) :
    70+z*13+700*(z+1)^2+100+4000*(x+y+2*z+1)^2+
      200*(γ+1)*(z+1)^2 ≤ base γ * N^2 := by
  have p := Nat.pow_le_pow_left (show x+y+2*z+1 ≤ 4*N by omega) 2
  have q := Nat.pow_le_pow_left (show z+1 ≤ N by omega) 2
  have u := Nat.mul_le_mul_left γ q
  have g : z+1 ≤ N^2 := (show z+1 ≤ N by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  unfold base
  nlinarith only [p,q,u,g,Nat.zero_le z]

def rate (γ l a r : ℕ) := base γ+2*l+2*a*r^2

private theorem core {a r l y j k b v : ℕ} (x : y ≤ N) (z : N ≤ M^2) (p : 0 < b)
    (b₀ : v ≤ base γ*N^2) :
    v+l*N*y*(2*b)+a*((r*N)^2*(2*b)+r*N*(r*M)*(2*k)) ≤
      rate γ l a r * N * M * (M*b+j+k) := by
  have h := b₀.trans (Nat.le_mul_of_pos_right _ p)
  have c : N^2 ≤ N*M^2 := by rw [sq N];exact Nat.mul_le_mul_left _ z
  have e : N*y ≤ N*M^2 := Nat.mul_le_mul_left _ (x.trans z)
  unfold rate
  nlinarith only [h,Nat.mul_le_mul_right b (Nat.mul_le_mul_left (base γ) c),
    Nat.mul_le_mul_left (l*b) e,Nat.mul_le_mul_left (a*r^2*b) c,
    Nat.zero_le (base γ*N*M*j),Nat.zero_le (base γ*N*M*k),
    Nat.zero_le (l*N*M*j),Nat.zero_le (l*N*M*k),Nat.zero_le (a*r^2*N*M*j)]

def coeff (d : Plan ε (Axes T I) K) (γ f t c : ℕ) (C : ℝ) :=
  rate γ (d.bill γ f t c) (fee C ε (dim d)) (pad d.ties d.N)

theorem account (r : Room d tt ii M) (q : Cap) (γ f t c : ℕ) (C : ℝ) (j k : ℕ) :
    fare d tt ii γ f t c (fee C ε (dim d)) (dim d) (bound d M) (2*q.root) k ≤
      coeff d γ f t c C * d.N * M * (M*q.root+j+k) := by
  have u := overhead r.terminals r.pairs r.len γ
  apply le_trans _ (core (a:=fee C ε (dim d)) (l:=d.bill γ f t c)
    (r:=pad d.ties d.N) (j:=j) (k:=k) (show d.axis.len ≤ d.N by have := r.len;omega)
    r.cover q.pos u)
  unfold fare setupFee total Batch.fee outlay Blocking.Tree.budget Plan.fee dim bound
  exact le_of_eq (by ring)

end
end FastLDMI.Platter
