import GeneralMatching.Perturb.Cells

/-! 一個の乱数だけを変えたとき、各行の制約値の二次成分の傾きは零または一。 -/
namespace GM.Param
open Coins Function Twin Move Finset
noncomputable section

variable {Q : Graph} {F : Tree} {G : Network} {R A : Nodes} {y : ℕ → ℝ}
  {x : Draw Q} {k : Slots Q} {l : Draw Q → Clauses}

def line (x : Draw Q) (k : Slots Q) (u : Word Q) := sample (update x k u)

def BinarySlope (s : Word Q → ℝ) (f : Word Q → Directed.Weight) :=
  ∃ n : ℤ, |n| ≤ 1 ∧ ∀ u v, f v = f u + rise n (s v-s u)

theorem BinarySlope.affine {s : Word Q → ℝ} {f : Word Q → Directed.Weight}
    (h : BinarySlope s f) (U : Set (Word Q)) : LinearOn s U f := by
  obtain ⟨n,_,p⟩ := h
  let u : Word Q := fun _ => false
  refine ⟨f u - rise n (s u),n,fun v _ => ?_⟩
  rw [p u v]
  ext <;> simp [rise]
  ring

theorem BinarySlope.const (a : Directed.Weight) :
    BinarySlope (@amount Q) (fun _ => a) := ⟨0,by simp,by simp [rise]⟩

theorem one_slot (x : Draw Q) (k : Slots Q) (i : ℕ) (c : ℝ) :
    BinarySlope (@amount Q) (fun u => (c,line x k u i)) := by
  by_cases he : i = k
  · subst i
    refine ⟨1,by simp,fun u v => ?_⟩
    simp [line,sample_update,rise]
  · simp only [line,sample_other _ _ _ he]; exact BinarySlope.const _

theorem tint_line (x : Draw Q) (k : Slots Q) (A : Nodes) (y : ℕ → ℝ) (i : ℕ) :
    BinarySlope (@amount Q) (fun u => ofLex (tint A y (line x k u) i)) := by
  by_cases h : i ∈ A
  · simp only [tint,ofLex_toLex,slice,if_pos h]
    exact one_slot ..
  · simp only [tint,ofLex_toLex,slice,if_neg h]
    exact BinarySlope.const _

theorem extra_line (x : Draw Q) (k : Slots Q) (R : Nodes) (e : ℕ) (c : ℝ) :
    BinarySlope (@amount Q) (fun u => (c,extraCost Q.n R (line x k u) e)) := by
  by_cases h : e ∈ R
  · simp only [extraCost,if_pos h]; exact BinarySlope.const _
  · simp only [extraCost,if_neg h]; exact one_slot ..

theorem edge_line (x : Draw Q) (k : Slots Q) (R A : Nodes) (F : Tree) (G : Network)
    (e : ℕ) (U : Set (Word Q)) :
    Affine amount U (fun u => dyedCost F G R A Q.n (line x k u) e) := by
  have a : Affine amount U (fun u => toLex (G.w e,extraCost Q.n R (line x k u) e)) :=
    (extra_line x k R e (G.w e)).affine _
  have h (i) (_ : i ∈ F.I) : Affine amount U (fun u => tint A 0 (line x k u) i) :=
    (tint_line x k A 0 i).affine _
  apply (a.add (Affine.charge (p:=fun u => tint A 0 (line x k u)) h G.toEnds e)).congr
  intro u _
  rw [tint_charge,←toLex_add,dyedCost]
  simp [charge]

theorem varies (rows : ∀ x, Rows F G (dyedCost F G R A Q.n (sample x))
    (tint A y (sample x)) (l x)) (x : Draw Q) (k : Slots Q) :
    Twin.Varies (@amount Q) Set.univ (fun u => l (update x k u)) := by
  intro u _ a ha
  rcases (rows (update x k u)).mem.mp ha with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨e,he,rfl⟩
  · exact ⟨0,by simp,fun v _ => ⟨_,(rows (update x k v)).root hi,rfl,rfl,by simp [rise]⟩⟩
  · exact ⟨0,by simp,fun v _ => ⟨_,(rows (update x k v)).floor hi,rfl,rfl,by simp [rise]⟩⟩
  · obtain ⟨n,hn,t⟩ := tint_line x k A y i
    refine ⟨n,hn,fun v _ => ⟨_,(rows (update x k v)).cap hi,?_⟩⟩
    simp only [lhs,rhs,bound,capRow,true_and]
    unfold line at t
    exact t u v
  · obtain ⟨n,hn,t⟩ := extra_line x k R e (slack F G.toEnds G.w y e)
    refine ⟨n,hn,fun v _ => ⟨_,(rows (update x k v)).edge he,?_⟩⟩
    simp only [lhs,rhs,bound,edgeRow,dyed_slack,ofLex_toLex,true_and]
    unfold line at t
    exact t u v

end
end GM.Param
