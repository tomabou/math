import FastLDMI.Conjugate.Factor

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Conjugate
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}
open Peel Crossing
variable {J : Finset (Fin k)} {a b : Fin k} {U : Finset V} {v : Axis V}
variable {N₀ : ℕ → Matrix V V K} {π : ℕ → V → ℤ} {g : Fin k → Action V K}
  {X : Store V K}
open Fold
local notation "ticket" => (Fold.labels s g π)
local notation "entries" => (Fold.expose v (Response.began w Q) s g (sheet s g π N₀ Q))

theorem wipe (d : Fold.Schedule w Q g π N₀) (v : Axis V) :
    main v D ticket = main v D (Fold.expose v (Response.began w Q) s g (sheet s g π N₀ Q)) := by
  classical
  unfold main
  rw [← d.wipe v,Wipe.transform]

theorem endpoint (d : Fold.Schedule w Q g π N₀)
    (u : PivotAt P Q X.q D) (f : Forest P All X (w.L k)) (z : w.x k = stripe X)
    (q : ∀ i, ¬ Mark s D i → Veil.act (ticket i) = Veil.act (s i)) :
    N₀ k = main v D ticket * Ground.turn D (remainder w v) := by
  obtain ⟨a,_,b⟩ := d.history v u f z
  rw [← b k le_rfl,wipe d v]
  exact transport w v a (fun _ => rfl) q ((b 0 (Nat.zero_le k)).trans d.start)

theorem unstep (h : IsUnit G.det) (B : Matrix V V K) :
    Gᵀ * Table.inBasis G B * G = B := by
  have u : Gᵀ * G⁻¹ᵀ = 1 := by rw [← transpose_mul,nonsing_inv_mul _ h,transpose_one]
  rw [Table.inBasis,← Matrix.mul_assoc,← Matrix.mul_assoc,u,Matrix.one_mul,Matrix.mul_assoc,
    nonsing_inv_mul _ h,Matrix.mul_one]

theorem source (w : Path P D s) (v : Axis V) :
    let H := main v D s
    Hᵀ * Table.inBasis (w.L k) (-P.mat) * H =
      Table.inBasis (remainder w v) (-P.mat) := by
  dsimp only
  rw [factor w v D,inBasis_mul,unstep (main_unit w v D)];rfl

theorem target (d : Fold.Schedule w Q g π N₀)
    (u : PivotAt P Q X.q D) (f : Forest P All X (w.L k)) (z : w.x k = stripe X)
    (q : ∀ i, ¬ Mark s D i → Veil.act (ticket i) = Veil.act (s i)) :
    let H := Shear.transport true (omitFlag D 0 v.len) (List.ofFn ticket)
    Hᵀ * Table.inBasis (Ground.turn D (remainder w v)) (-Q.mat) * H =
      Table.inBasis (N₀ k) (-Q.mat) := by
  rw [endpoint (v:=v) d u f z q,inBasis_mul]
  rfl

theorem conjugate (w : Path P D s) (v : Axis V) (u : PivotAt P Q X.q D) :
    Pivot (-Table.inBasis (remainder w v) (-P.mat)) D
      (-Table.inBasis (Ground.turn D (remainder w v)) (-Q.mat)) := by
  rw [neg_basis,neg_basis]
  exact transformed u.pivot (remainder_split w v u.toSwitch) (remainder_unit w v u.toSwitch)
    (switched_unit w v u.toSwitch)

end
end FastLDMI.Conjugate
