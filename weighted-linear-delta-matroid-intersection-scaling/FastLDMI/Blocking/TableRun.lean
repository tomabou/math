import FastLDMI.Blocking.ProbeCell
import FastLDMI.Blocking.Scatter

/-! The sparse matrix and its row supports are both computed by this
single pass over the candidate list. -/
namespace FastLDMI.Blocking.Emit
open LDMI Sparse Forest MM Finset
open Sparse.Step (fee)
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

variable {X : Type} [DecidableEq X]


def scatter (x : Axis X) (s : Sheet X K n) : List (Fin n × Fin n) → Result (State K n)
  | [] =>
    let r := create.run ()
    ⟨r.value,2+1+r.cost⟩
  | e::L =>
    let b := scatter x s L
    let v := (probe x).run (s,e)
    let r := save.run (b.value,e,v.value)
    ⟨r.value,2+2+1+b.cost+2+v.cost+4+r.cost⟩

def restricted (A : Forest.Mat K n) (L : List (Fin n × Fin n)) : Forest.Mat K n :=
  fun i j => if (i,j) ∈ L then A i j else 0

omit [DecidableEq K] in
theorem restricted_nil (A : Forest.Mat K n) : restricted A [] = (blank K n).1 := by
  funext i j
  simp [restricted,blank]

theorem restricted_cons (A : Forest.Mat K n) {a : State K n}
    {L : List (Fin n × Fin n)} (e : a.1 = restricted A L) (i j : Fin n) :
    (put a i j (A i j)).1 = restricted A ((i,j)::L) := by
  funext u w
  rw [put_entry,e]
  by_cases c : i = u ∧ j = w
  · obtain ⟨rfl,rfl⟩ := c
    by_cases b : (i,j) ∈ L
    · simp [restricted,b]
    simp [restricted,b]
  have d : (u,w) ≠ (i,j) := by rintro z; cases z; exact c ⟨rfl,rfl⟩
  rw [if_neg (by tauto)]
  simp [restricted,d]

theorem scatter_aux (x : Axis X) (s : Sheet X K n) (L : List (Fin n × Fin n)) :
    let r := scatter x s L
    r.value.1 = restricted (evaluation s) L ∧ Listed r.value.1 r.value.2 ∧
    mass r.value.2 ≤ L.length ∧ r.cost ≤ 1800*(1+L.length)*fee n := by
  have f := fee_ge n
  induction L with
  | nil =>
    simp only [scatter,create_run,List.length_nil,restricted_nil]
    exact ⟨trivial,blank_listed,by simp [mass,blank],
      by have := create_le (K:=K) (n:=n); omega⟩
  | cons e L ih =>
    rcases e with ⟨i,j⟩
    obtain ⟨m,k,h,w⟩ := ih
    have a := probe_le x (s,i,j)
    have b := save_le ((scatter x s L).value,(i,j),evaluation s i j)
    have c := put_mass (scatter x s L).value i j (evaluation s i j)
    simp only [scatter,probe_run,save_run,List.length_cons]
    refine ⟨restricted_cons _ m _ _,put_listed k _ _ _,by omega,?_⟩
    simp only [mul_add,add_mul,mul_assoc,mul_one] at w ⊢
    omega

theorem scatter_spec (x : Axis X) (s : Sheet X K n) (L : List (Fin n × Fin n))
    (cover : ∀ i j, evaluation s i j ≠ 0 → (i,j) ∈ L) :
    let r := scatter x s L
    r.value.1 = evaluation s ∧ Listed (evaluation s) r.value.2 ∧
    mass r.value.2 ≤ L.length ∧ r.cost ≤ 1800*(1+L.length)*fee n := by
  obtain ⟨e,t,k,l⟩ := scatter_aux x s L
  have eq : restricted (evaluation s) L = evaluation s := by
    funext i j
    rw [restricted]
    split
    · rfl
    rename_i u
    exact (by_contra fun n => u (cover _ _ n)).symm
  rw [eq] at e
  rw [e] at t
  exact ⟨e,t,k,l⟩
end
end FastLDMI.Blocking.Emit
