import NR15.Root.LayerCost

/-! Semantic progress and explicit controller budget in one layer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}
  {x : Stencil F} {μ : Mem ℕ} {u : Stack}
  {l : Layer} {y : Desk}

def limit (n : ℕ) := n*(3+n)
def cost (n d : ℕ) := (48+4*ticks n)*(d+1)
def fuel (n : ℕ) := (48+4*(n+2))*(limit n + 1)
def rate (n d : ℕ) := Engine.time n (cost n d)

theorem cost_ge (n d : ℕ) : d+1 ≤ cost n d :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem rate_ge (n d : ℕ) : 1+(d:ℝ) ≤ rate n d := by
  rw [add_comm,← Nat.cast_one,← Nat.cast_add]
  exact Engine.time_ge _ (cost_ge _ _)

theorem rate_pos (n d : ℕ) : 1 ≤ rate n d :=
  le_trans (by simp) (rate_ge n d)

theorem rate_step (n d c : ℕ) (h : c ≤ d) : Engine.time n (c+1) ≤ rate n d :=
  Engine.time_mono _ ((Nat.add_le_add_right h 1).trans (cost_ge _ _))

theorem budget {n d : ℕ} (h : d ≤ limit n) : cost n d ≤ fuel n :=
  Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left _ (tick_bounds n).2) _)
    (Nat.add_le_add_right h 1)

theorem Valid.bound (p : Valid K L δ e χ x μ A) (h : At x e (edges K δ) A l)
    (b : Base e (edges K δ) (core (edges K δ) A) y r) :
    vault (cap x) (charge x μ) e r (graft x l y r) + 5*(front l).1 + 4 ≤
      cost (cap x) (Layers.units x μ e (rim (edges K δ) A)) := by
  have a := p.funds h b
  have c := (p.tape h).2
  have g (V M T D : ℕ) (j : V ≤ (36+4*T)*D) (y : M ≤ D) :
      V + 5*M + 4 ≤ (48+4*T)*(D+1) := by nlinarith
  exact g _ _ _ _ a ((Nat.le_add_right _ _).trans c)

def start (x : Stencil F) (l : Layer) (w : Desk) (a : Mem ℕ) :=
  (((cap x,(((x.1.1,a),before l,color x) : Sparse.Data F)),World.init w (front l)),fuel (cap x))

theorem Valid.run (p : Valid K L δ e χ x μ A) (h : At x e (edges K δ) A l)
    (b : Base e (edges K δ) (core (edges K δ) A) y r)
    (j : Layers.units x μ e A ≤ limit (cap x)) :
    ∃ w f t, Engine.run Sparse.probe
      (start x l (graft x l y r) (choices x (before l) (front l)))
      ((cap x,data x (before l) (front l)),w) t ∧
      t ≤ rate (cap x) (Layers.units x μ e (rim (edges K δ) A)) ∧
      Desk.Valid (sparseTrial K L A) δ e w.1 f ∧ World.Verdict (sparseTrial K L A) e w f := by
  have g := p.bound h b
  have v := budget (show Layers.units x μ e (rim (edges K δ) A) ≤ limit (cap x) from
    (sum_le_sum_of_subset (rim_sub ..)).trans j)
  obtain ⟨a,c,w,u,f,⟨z,q⟩,m,d,t,y₁,k⟩ :=
    (p.setup h.active h.scan).supplies.initial (p.restore h b) ⟨rfl,rfl⟩
      p.size p.links (show Stack.Names e (front l) _ from h.scan.1) (fun _ => locate)
      (k:=fuel (cap x)) (by
        change vault (cap x) (charge x μ) e r (graft x l y r) + _ + _ + 0 ≤ _
        omega)
  subst a
  change u+c ≤ vault (cap x) (charge x μ) e r (graft x l y r) + _ + _ + _ + _ at k
  exact ⟨w,f,_,m,Engine.time_mono _ (by omega),d,t⟩

end NR15.Root.DNS.Layers
