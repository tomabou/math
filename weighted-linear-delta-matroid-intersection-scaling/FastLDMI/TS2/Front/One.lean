import FastLDMI.TS2.Front.Choose

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Buckets
noncomputable section
namespace Front

open MM Schur
open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n l j k m : ℕ} {L M : List V} {w : V → ℕ} {x y : V}
    {A : Matrix V (Fin n) K} {s : Seed}

variable {P Q : Picks V K n} {r : Report K m n} {e : Fin m → V}

def sample (A : Matrix V (Fin n) K) (e : Fin m → V) :=
  Pulse.fill (Strip.fin m) (Strip.fin n) fun i j => do
    let k ← read e i
    cell A k j

theorem sample_val (A : Matrix V (Fin n) K) (e : Fin m → V) :
    (sample A e).val = A.submatrix e id := rfl

theorem sample_time (A : Matrix V (Fin n) K) (e : Fin m → V) :
    (sample A e).time ≤ 6+m*(8+n*15) := by
  have v := Pulse.fill_time (Strip.fin m) (Strip.fin n)
    (p := fun i j => do let k ← read e i; cell A k j) (n:=11) (fun _ _ => le_rfl)
  simp only [Strip.fin_len] at v
  exact v

def one (s : Seed) (A : Matrix V (Fin n) K) (L : List V) := do
  let e ← Pulse.vector L
  let F ← sample A e
  let r ← Pulse.invoke (eliminate s F)
  collect e r

def Fit (s : Seed) (K : Type) [Field K] (n c : ℕ) :=
  Good s ∧ 0 < n ∧ ∀ m, m ≤ 2*n → budget s K m n (depth m n) ≤ c*n*n

theorem one_ok {c : ℕ} (f : Fit s K n c)
    (u : L.Nodup) (g : L.Pairwise fun i j => w j ≤ w i) (h : L.length ≤ 2*n)
    (A : Matrix V (Fin n) K) :
    Basis w A L (one s A L).val ∧ (one s A L).time ≤ (190+c)*n*n := by
  let F := A.submatrix L.get id
  have v := eliminate_valid f.1 F
  obtain ⟨r,t,z,_,b⟩ := eliminate_total f.1 F
  have z' : (eliminate s F).cost = t := congrArg MM.Result.cost z
  have c₁ := z'.le.trans (b.trans (f.2.2 L.length h))
  have c₂ := sample_time A L.get
  have c₃ := collect_time L.get (eliminate s F).value
  simp only [one,bind_time,bind_val,Pulse.vector_val,collect_val,sample_val,Pulse.invoke_val,
    Pulse.invoke_time,Pulse.vector_time]
  refine ⟨chosen_ok v u g,?_⟩
  have a := f.2.1
  unfold F at c₁ c₃
  nlinarith [Nat.mul_le_mul_right n h,Nat.mul_le_mul_left n a]

end Front

end
end FastLDMI.TS2
