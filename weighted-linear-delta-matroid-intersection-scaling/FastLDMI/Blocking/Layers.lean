import FastLDMI.Blocking.Ramp
import FastLDMI.ScalingCode

/-!
# One complete deterministic sparse graded sweep

The time includes path storage, sparse propagation and basis selection.
Positions use local addresses, whereas the at-most-two coordinates
of an output retain their original external addresses.
-/

namespace FastLDMI.Blocking.Layers
open Sparse Forest MM
open Sparse.Step (fee)

structure Input (K : Type) (n d : ℕ) where
  A : Forest.Mat K n
  T : Cols n
  m : Fin n → Fin n
  g : Fin n → ℤ
  e : Fin n → Bool
  rows : Fin n → Word.Short K d
  o : Fin n
  h : ℕ

variable {K : Type} [Field K] [DecidableEq K] {n d : ℕ}
    {R : Records (Fin n) K} {T : Cols n} {o : Fin n} {h : ℕ}
    {rows : Fin n → Word.Short K d}

def loop (u : Input K n d) (p : ℤ) (k : ℕ) :=
  let r := forward K u.m u.g u.e u.T u.o p k
  let L := lower u.g r.value.1 u.rows p k
  let F := genesis K u.T u.m u.g u.h r.value.2
  let v := assemble u.A u.T u.m u.g r.value.1 r.value.2 u.rows (2*u.h) u.h L.value F.value k
  (⟨v.value.1,5+2+r.cost+3+2+L.cost+5+2+F.cost+8+4+3+v.cost+1⟩ : Result (Book K n d))

def solve (u : Input K n d) :=
  let p := lookup u.g u.o
  let r := loop u p.value ((u.h:ℤ)-p.value).toNat
  (⟨r.value,2+p.cost+2+1+1+4+3+r.cost⟩ : Result (Book K n d))

def inputs (R : Records (Fin n) K) (T : Cols n) (o : Fin n) (h : ℕ)
    (rows : Fin n → Word.Short K d) : Input K n d :=
  ⟨R.A,T,R.m,R.g,mask R,rows,o,h⟩

theorem loop_spec (a : Plane R o h) (u : Listed R.A T) (b : FitPair R o rows)
    {k : ℕ} (e : R.g o+(k:ℤ) = h) :
    let r := loop (inputs R T o h rows) (R.g o) k
    Rack R o rows (R.g o) (k+k) r.value ∧
    r.cost ≤ 50000*((k+1)*(1+n)+mass T)*(fee n+fee d) := by
  obtain ⟨p,q,c⟩ := forward_spec a u e
  obtain ⟨l,z⟩ := lower_spec a p e.le rows
  obtain ⟨f,x⟩ := genesis_spec a u (forward K R.m R.g (mask R) T o (R.g o) k).value.1
  obtain ⟨r,_,w⟩ := assemble_spec a p u b f l e le_rfl
  replace w := w.trans (show _ ≤ 19001*((k+1)*(1+n)+mass T+mass T)*(fee n+fee d)
    from by gcongr <;> exact window_le ..)
  have := fee_ge n
  simp only [loop,inputs,q,← a.even]
  refine ⟨r,?_⟩
  simp only [mul_add,add_mul,mul_assoc,mul_one,one_mul] at c x z w ⊢
  omega

def limit (R : Records (Fin n) K) (o : Fin n) (h : ℕ) := 2*((h:ℤ)-R.g o).toNat

def bound (T : Cols n) (h d : ℕ) := 50001*((h+1)*(1+n)+mass T)*(fee n+fee d)

theorem solve_spec (a : Plane R o h) (u : Listed R.A T) (b : FitPair R o rows) :
    let r := solve (inputs R T o h rows)
    Rack R o rows (R.g o) (limit R o h) r.value ∧ r.cost ≤ bound T h d := by
  let k := ((h:ℤ)-R.g o).toNat
  have := a.low
  have := a.nonneg
  have e : R.g o+(k:ℤ) = h := by unfold k; omega
  have l : k ≤ h := by omega
  obtain ⟨v,c⟩ := loop_spec a u b e
  replace c := c.trans (show _ ≤ 50000*((h+1)*(1+n)+mass T)*(fee n+fee d) from by gcongr)
  have lo := fee_ge n
  have p : (lookup R.g o).cost ≤ fee n :=
    (lookup_le ..).trans (by unfold Step.fee Core.fee; have := price_le n; omega)
  constructor
  · rw [limit,two_mul]
    exact v
  change 2+(lookup R.g o).cost+2+1+1+4+3+(loop (inputs R T o h rows) (R.g o) k).cost ≤ _
  simp only [bound,mul_add,add_mul,mul_assoc,mul_one,one_mul] at c ⊢
  have dd := fee_ge d
  omega

def task : Scaling.Task (Input K n d) (Book K n d) := fun u L t => solve u = ⟨L,t⟩

theorem deterministic : Scaling.Task.Deterministic (task (K := K) (n := n) (d := d)) :=
  fun h k => Result.mk.inj (h.symm.trans k)

theorem complete (a : Plane R o h) (u : Listed R.A T) (b : FitPair R o rows) :
    ∃ L t, task (inputs R T o h rows) L t ∧
      Rack R o rows (R.g o) (limit R o h) L ∧ t ≤ bound T h d :=
  ⟨_,_,rfl,solve_spec a u b⟩

end FastLDMI.Blocking.Layers
