import FastLDMI.Scant.Sparse

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Scant
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable [DecidableEq K]

def plain (v : Axis V) (w : Axis W) (C : Finset V) (b : Bool)
    (r : List (Event V K)) (A : Matrix V W K) := do
  let l ← test b (fun _ => ref r) (fun _ => rev r [])
  taps v w C b l A

theorem plain_ok (v : Axis V) (w : Axis W) (t : ListOK C r) (b : Bool)
    (A : Matrix V W K) :
    (plain v w C b r A).Ensures (fun B => Bᵀ = Aᵀ * action b r)
      (7 + r.length*(39+47*v.len+57*C.card)+20*w.len*mass r) := by
  have k := taps_ok v w t b A
  have j := taps_ok v w t.rev b A
  have h : mass r.reverse = mass r := by simp [mass]
  rw [List.length_reverse,h] at j
  rw [← product_pieces t b]
  unfold plain Ensures
  cases b
  · simp only [bind_time,bind_val,test_val,test_time,Bool.false_eq_true,if_false,rev_time,
      rev_val,List.append_nil]
    refine ⟨j.1,?_⟩
    linarith only [j.2]
  simp only [bind_time,bind_val,test_val,test_time,if_true,ref_val,ref_time]
  refine ⟨k.1,?_⟩
  linarith only [k.2,Nat.zero_le r.length]

structure Setup (T : MM.Seed) (K : Type) [Field K] (v : Axis V) (w : Axis W)
    (M β R : ℕ) : Prop where
  side : 1 ≤ M
  rows : w.len ≤ 3*M^2
  base : v.len ≤ M^2
  fuel : Supply T K (M^2) β
  bits : v.len.log2+1 ≤ R
  scale : 4 ≤ R

def toll (M β R a z p : ℕ) := 24000*β*R*M^2*(z+1+R*a+M*p)

theorem plain_limit (F : Setup T K v w M β R) (y : C.card ≤ M)
    (z : r.length ≤ R*M) (e : Stack C r q f) (d : ∀ i, f i ≤ R+p) :
    7 + r.length*(39+47*v.len+57*C.card)+20*w.len*mass r ≤ toll M β R C.card r.length p := by
  have h := F.scale
  have a := F.side
  have a₂ : M ≤ M^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ a
  have u : mass r ≤ 2*R*(r.length+1+R*C.card+M*p) := by
    apply (mass_bound e d).trans
    have i := Nat.mul_le_mul_right p y
    have v := Nat.mul_le_mul_right p z
    have j := Nat.mul_le_mul_right (M*p) h
    have k := Nat.mul_le_mul_right r.length h
    have l := Nat.mul_le_mul_left (R*C.card) h
    linarith only [i,v,j,k,l,h,Nat.zero_le (M*p),Nat.zero_le r.length,Nat.zero_le (R*C.card)]
  have b := Nat.mul_le_mul (Nat.mul_le_mul_left 20 F.rows) u
  let Z := R*M^2*(r.length+1+R*C.card+M*p)
  have s : r.length*(M^2) ≤ Z := by
    unfold Z
    rw [mul_comm r.length]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by omega)) (by omega)
  have q : 1 ≤ Z := by
    change 0 < Z
    unfold Z
    have : 0 < R := by omega
    positivity
  have t₀ := Nat.mul_le_mul_left r.length F.base
  have t₁ := Nat.mul_le_mul_left r.length (y.trans a₂)
  have t₂ := Nat.mul_le_mul_left r.length (a.trans a₂)
  have t₃ := Nat.le_mul_of_pos_left Z F.fuel.pos
  unfold toll
  dsimp only [Z] at q s t₃
  linarith only [b,q,s,t₀,t₁,t₂,t₃,Nat.zero_le (r.length*(M^2))]

end
end FastLDMI.Scant
