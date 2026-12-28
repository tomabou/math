import GMP.Cluster.Spec
import GMP.Queries.Digit.Walk
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Parity on the expanded tree

The odd vertices determine any edge set. For clarity we prove the
identity by adjoining a single root column to the incidence matrix.
The inverse rows are the fundamental cuts and the all-ones row. These
matrices occur only in the proof. The scalar computation below needs
the three incident ranks and two endpoint membership tests.
-/

namespace GMP.Cluster

open GMP.Queries.Digit Finset Matrix

def flag (P : Prop) [Decidable P] : Bit := if P then 1 else 0

def crossing (s : Store) (e x y : ℕ) : Bit :=
  flag ((path s e x y).1 = true)

def odd (s : Store) (W : ℕ → Bit) (x : ℕ) : Bit :=
  let p := (links s x).1
  W p.1 + W p.2.1 + W p.2.2

variable {s : Store} {N e x y : ℕ}

theorem path_zero (g : Incidence s N) (x y : ℕ) : (path s 0 x y).1 = false := by
  simp [← Bool.not_eq_true,(path_spec _ _ _ _).1,g.null,inside]

theorem crossing_zero (g : Incidence s N) (x y : ℕ) : crossing s 0 x y = 0 := by
  simp [crossing,flag,path_zero g]

namespace Incidence

abbrev Ix (N : ℕ) := Fin (N+1)

def vtx {N : ℕ} (x : Ix N) := x.val + 1

def rank (N : ℕ) (x : ℕ) (hx : Valid (N+1) x) : Ix N := ⟨x-1,by unfold Valid at *; omega⟩

theorem valid (x : Ix N) : Valid (N+1) (vtx x) := by unfold Valid vtx; omega

theorem vtx_rank (hx : Valid (N+1) x) : vtx (rank N x hx) = x := by
  unfold vtx rank Valid at *
  simp only
  omega

theorem injective : Function.Injective (@vtx N) := by
  intro x y eq
  exact Fin.ext (Nat.succ.inj eq)

open Classical in
noncomputable def dual (s : Store) (N : ℕ) : Matrix (Ix N) (Ix N) Bit :=
  fun e x => if e.val = 0 then 1 else flag (inside (cut s e.val) (vtx x))

open Classical in
noncomputable def incidence (s : Store) (N : ℕ) : Matrix (Ix N) (Ix N) Bit :=
  fun x e => if e.val = 0 then flag (x.val = 0) else flag (touches s (vtx x) e.val)

theorem dual_sum (s : Store) (e u v : Ix N) (pos : e.val ≠ 0) :
    dual s N e u + dual s N e v = crossing s e.val (vtx u) (vtx v) := by
  classical
  by_cases a : inside (cut s e.val) (vtx u) <;> by_cases b : inside (cut s e.val) (vtx v) <;>
    simp [dual,pos,crossing,flag,(path_spec _ _ _ _).1,a,b,CharTwo.add_self_eq_zero]

theorem inverse (g : Incidence s N) : dual s N * incidence s N = 1 := by
  classical
  ext e f
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases hf : f.val = 0
  · have fz : f = 0 := Fin.ext hf
    subst f
    have entry (u : Ix N) : incidence s N u 0 = if u = 0 then 1 else 0 := by
      simp only [incidence,flag,Fin.ext_iff,Fin.val_zero,ite_true]
    simp only [entry,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    by_cases he : e.val = 0
    · simp [dual,he,Fin.ext_iff]
    have out := g.outside e.val ⟨by omega,by omega⟩
    simp [dual,he,Fin.ext_iff,flag,vtx,out]
  obtain ⟨a,b,ha,hb,ne,touch,test⟩ := g.ends f.val ⟨by omega,by omega⟩
  let u := rank N a ha
  let v := rank N b hb
  have au : vtx u = a := vtx_rank ha
  have bv : vtx v = b := vtx_rank hb
  have diff : u ≠ v := by rintro eq; exact ne (au.symm.trans ((congrArg vtx eq).trans bv))
  have entry (x : Ix N) :
      incidence s N x f = (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
    have iff : touches s (vtx x) f.val ↔ x = u ∨ x = v := by
      rw [touch _ (valid _),← au,← bv,injective.eq_iff,injective.eq_iff]
    by_cases eu : x = u
    · have yes := iff.mpr (.inl eu)
      subst x
      simp [incidence,hf,flag,yes,diff]
    simp [incidence,hf,flag,iff,eu]
  simp only [entry,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  by_cases he : e.val = 0
  · simp [dual,he,Fin.ext_iff,Ne.symm hf,CharTwo.add_self_eq_zero]
  rw [dual_sum s e u v he,au,bv]
  simp [crossing,flag,test e.val ⟨by omega,by omega⟩,Fin.ext_iff]

theorem dual_inverse (g : Incidence s N) : incidence s N * dual s N = 1 :=
  mul_eq_one_comm.mp g.inverse

end Incidence
end GMP.Cluster
