import GeneralMatching.Update.Objective
import GeneralMatching.Update.Traffic

/-! (4) の係数比較を、輸送の保存式と二種類の試験関数から得る。 -/
namespace GM.Move
open Finset Twin
noncomputable section

def coeff (G : Network) (s : ℕ → Money) (m : Clause → ℕ) (e : ℕ) :=
  m (edgeRow G.toEnds s e)

def volume (F : Tree) (G : Network) (x : ℕ → ℕ) (i : ℕ) :=
  load G.toEnds (outsideSet F G) x (F.D i)

def unitAt (i j : ℕ) : ℝ := if j = i then 1 else 0

variable {F : Tree} {G : Network} {c y z : ℕ → Money} {l : Clauses}
  {q L : ℕ} {w : ℕ → ℕ} {d : Twin.Objective} {m : Clause → ℕ} {i j : ℕ}

theorem height_unit (hi : i ∈ F.I) (j : ℕ) :
    F.height (unitAt i) j = if j ∈ F.D i then 1 else (0:ℝ) := by
  simp [Tree.height,unitAt,hi]

theorem volume_test (x : ℕ → ℕ) (F : Tree) (G : Network) (i : ℕ)
    {u : ℕ → ℝ} (eq : F.leaves = G.V)
    (he : ∀ v ∈ F.I, u v = if v ∈ F.D i then 1 else 0) :
    ∑ e ∈ outsideSet F G, (x e:ℝ) * (u (G.a e)+u (G.b e)) = volume F G x i := by
  rw [volume,load_eq,Nat.cast_sum]
  apply sum_congr rfl
  intro e h
  obtain ⟨ha,hb⟩ := bounds_I eq (outside_sub F G h)
  rw [he _ ha,he _ hb]
  split_ifs <;> simp [mul_add]

structure Tests (F : Tree) (G : Network) (c y : ℕ → Money) (L : ℕ)
    (w : ℕ → ℕ) (m : Clause → ℕ) : Prop where
  trial : ∀ b r : ℕ → ℝ,
    (∑ i ∈ F.R, (m (nonneg i):ℝ) * (-b i + -b i)) +
    (∑ i ∈ F.I, (m (floorRow F i):ℝ) * -r i) +
    (∑ i ∈ F.branch, (m (capRow F y i):ℝ) * r i) +
    (∑ e ∈ outsideSet F G, (coeff G (slack F G.toEnds c y) m e:ℝ) *
      (delta F b r (G.a e) + delta F b r (G.b e))) =
    2 * ((∑ i ∈ F.R, b i * ((L:ℝ)-w i)) - (∑ i ∈ F.I, r i) * L)

theorem tests (h : Target F L w d) (row : Rows F G c y l)
    (sol : Solves d l m z) : Tests F G c y L w m := by
  constructor
  intro b r
  have t := sol.identity (assign F b r)
  rw [row.sum,h.value] at t
  simp only [eval_nonneg,eval_floor,eval_cap,eval_edge,node_value,inc_value] at t
  have a : (∑ i ∈ F.I, dec F (assign F b r) i) = ∑ i ∈ F.I, r i :=
    sum_congr rfl fun _ hi => dec_value b r hi
  have a' := sum_congr (s₁:=F.I) rfl (fun i hi => congrArg (fun u => (m (floorRow F i):ℝ)* -u)
    (dec_value b r hi))
  have b' := sum_congr (s₁:=F.branch) rfl (fun i hi => congrArg (fun u => (m (capRow F y i):ℝ)*u)
    (dec_value b r (F.branch_sub hi)))
  dsimp only at a' b'
  rw [a,a',b'] at t
  exact t

namespace Tests

theorem root (h : Tests F G c y L w m) (eq : F.leaves = G.V) (hi : i ∈ F.R) :
    volume F G (coeff G (slack F G.toEnds c y) m) i + 2*w i =
      2*L + 2*m (nonneg i) := by
  have test := h.trial (unitAt i) 0
  have t := volume_test (coeff G (slack F G.toEnds c y) m) F G i
    (u:=delta F (unitAt i) 0) eq (by
      intro v hv
      have iff : F.top v = i ↔ v ∈ F.D i := ⟨fun e => e ▸ Tree.located hv,Tree.top_eq hi⟩
      simp [delta,Tree.height,unitAt,iff])
  rw [t] at test
  have u : (∑ j ∈ F.R, (m (nonneg j):ℝ) * (-unitAt i j + -unitAt i j)) =
      -2*(m (nonneg i):ℝ) := by
    rw [sum_eq_single_of_mem i hi]
    · simp [unitAt]; ring
    · intro j _ hn; simp [unitAt,hn]
  rw [u] at test
  simp [unitAt,hi,ite_mul] at test
  have val : (volume F G (coeff G (slack F G.toEnds c y) m) i:ℝ) + 2*w i =
      2*L + 2*(m (nonneg i):ℝ) := by linarith
  exact_mod_cast val

theorem node (h : Tests F G c y L w m) (eq : F.leaves = G.V) (hi : i ∈ F.I) :
    volume F G (coeff G (slack F G.toEnds c y) m) i + m (floorRow F i) =
      2*L + if i ∈ F.branch then m (capRow F y i) else 0 := by
  have test := h.trial 0 (fun j => -unitAt i j)
  have t := volume_test (coeff G (slack F G.toEnds c y) m) F G i
    (u:=delta F 0 (fun j => -unitAt i j)) eq (by
      intro v _
      rw [delta,Pi.zero_apply,zero_sub,Tree.height,sum_neg_distrib,neg_neg]; exact height_unit hi _)
  rw [t] at test
  simp [unitAt,hi,mul_ite,-Tree.mem_branch] at test
  have val : (volume F G (coeff G (slack F G.toEnds c y) m) i:ℝ) +
      m (floorRow F i) = 2*L + ((if i ∈ F.branch then m (capRow F y i) else 0):ℕ) := by
    by_cases he : i ∈ F.branch <;> simp [he] at test ⊢ <;> linarith
  exact_mod_cast val

end Tests
end
end GM.Move
