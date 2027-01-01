import FastLDMI.Arms.Finish.Correct
import FastLDMI.Arms.Finish.Bounds
open LDMI Finset
open scoped symmDiff

namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {A B Z : Matrix V V K} {s t u N : Finset V} {x y i j : V}
    {b k G m n r : ℕ} {l q : List V} {d : Axis V}
    {g : MM.Kernels} {ε S T C D : ℝ}

/-! # Deterministic capped ordinary finishing

No residual or maximality oracle is called. The only superlinear subroutine
on a full pivot batch is the verified indexed principal pivot.
-/

def solve (g : MM.Kernels) (d : Axis V) (A : Matrix V V K) (N : Finset V) (G : ℕ) :
    MM.Result (Finset V) :=
  let b := width (min G d.len) d.len
  let l := members d N
  let p := Pack.start d A
  let z := search g d b.value d.len G l.value p.value
  ⟨z.value,(b.cost+l.cost+p.cost+steps [.read,.read,.jump,.read,.read,.read,.jump,
    .read,.read,.jump,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.jump,
    .write])+z.cost⟩

theorem solve_ok (h : MM.Realizes g ε S T C D) (d : Axis V)
    (a : Alt A) (N : Finset V) (G : ℕ) :
    let z := solve g d A N G
    (∃ k : ℕ, Selected A N G z.value k) ∧ (z.cost:ℝ) ≤ bound C D ε d.len G := by
  obtain ⟨w,w₁⟩ := block_width d.len G
  obtain ⟨e,u,v⟩ := members_spec d N
  obtain ⟨q,p⟩ := Pack.start_ok d A
  have j : (members d N).value.length ≤ d.len := by
    rw [← List.toFinset_card_of_nodup u,e,d.length_eq]
    exact card_le_univ _
  have t := initial a (members d N).value.toFinset w.pos
  rw [← q] at t
  obtain ⟨k,f,y,r,s⟩ := search_ok h d G t u j j
  have r₁ : f*(width (min G d.len) d.len).value ≤ k := by
    simpa only [q,Pack.plain,List.length_nil,zero_add] using r
  have m := (card_le_card y.subset).trans ((List.toFinset_card_of_nodup u).le.trans j)
  rw [y.size] at m
  have z := r₁.trans (le_min y.cap (show k ≤ d.len by omega))
  constructor
  · refine ⟨k,?_⟩
    have h₁ : (Pack.start d A).value.current = A := by rw [q];rfl
    rw [h₁,e] at y
    exact y
  exact total_bound h w z j (by
    simp only [steps,List.length_cons,List.length_nil]
    omega) s

def task (g : MM.Kernels) (d : Axis V) :
    Scaling.Task (Matrix V V K × Finset V × ℕ) (Finset V) :=
  fun x u t => solve g d x.1 x.2.1 x.2.2 = ⟨u,t⟩

theorem deterministic (g : MM.Kernels) (d : Axis V) :
    Scaling.Task.Deterministic (task (K:=K) g d) :=
  fun h k => MM.Result.mk.inj (h.symm.trans k)

theorem same {p q : ℕ} (r : task g d (A,N,G) s p) (v : task g d (A,N,G) t q) :
    s = t ∧ p = q := MM.Result.mk.inj (r.symm.trans v)

theorem correct (h : MM.Realizes g ε S T C D) (d : Axis V)
    (a : Alt A) (N : Finset V) (G : ℕ) :
    ∃ s t k, task g d (A,N,G) s t ∧ s ⊆ N ∧ Reg A s ∧ s.card = 2*k ∧ k ≤ G ∧
      (k < G → ∀ u ⊆ N, s ⊆ u → Reg A u → u = s) ∧ (t:ℝ) ≤ bound C D ε d.len G := by
  obtain ⟨⟨k,p⟩,t⟩ := solve_ok h d a N G
  exact ⟨_,_,k,rfl,p.subset,p.regular,p.size,p.cap,p.maximal,t⟩

end
end FastLDMI.Arms.Finish
