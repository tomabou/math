import NR15.Retest.Board

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}
variable {o L K J : Mem ℕ} {hit : ℕ → ℕ → Bool} {Y₀ : Type} {y : Y}
  {z : Z} {B : Mem Bool}
variable {b₀ : ℕ → ℕ → Bool}
variable {A : Test F Y} {α β γ δ τ : ℝ}
variable {pay : Row (Request X) Y} {v₀ v₁ : Job X} {σ : Setup X}
variable {D₀ : Ready S H w o hit R A pay σ τ}

namespace Ready
variable (D₀ : Ready S H w o hit R A pay σ τ)
include D₀

theorem pos : 1 ≤ τ := (le_add_of_nonneg_left (by positivity)).trans (amount_pos.trans D₀.cheap)

theorem setup (v : 0 < t) :
    SetUp S H w (R.edge σ.2.2) (size σ) σ.1.1.2 t σ.2.1.2.2 :=
  { D₀.dag with rate := v }

theorem plan (v : 0 < t) (u : Works S w o t L) :
    ∃ p, choose R (σ,t,L) p τ ∧ Trail S w (R.edge σ.2.2) t p ∧ Limit S w t p ∧
      count S L w t p ≤ size σ + 2*total S w o ∧ Accurate S w o (R.edge σ.2.2) L t p := by
  have base := amount_pos.trans D₀.cheap
  rcases eq_or_ne t 1 with eq|ne
  · subst t
    refine ⟨w,⟨base,fun _ => D₀.shape,fun f => (f rfl).elim⟩,Trail.last D₀.dag.toDAG,
      (fun _ _ => by simp),count_le.trans (u.2.trans ?_),last⟩
    rw [one_mul];exact Nat.le_add_left ..
  have i := D₀.int.window (x:=σ.2.2) (a:=σ.2.1.2.2) (L:=L) (h:=σ.1.1.2) (t:=t)
  have j := spend (D₀.setup v) i u.2
  obtain ⟨z,k,y⟩ := j
  refine ⟨z.2.1,⟨base,fun g => (ne g).elim,fun _ => ⟨z,rate σ.1.1.2 (R.width σ.2.2) (σ.1.2.2 - σ.1.2.1) (total S w o),?_,?_,rfl⟩⟩,y.trail,y.limit,
    count_all.trans (y.cells.trans (Nat.add_le_add_right D₀.int.size _)),
    y.next D₀.dag.toDAG (by omega)⟩
  · rw [D₀.shape] at k ⊢
    exact k
  exact (amount_le ((Nat.sub_le _ _).trans D₀.int.stop)).trans D₀.cheap

theorem advance (v : 0 < t) (u : Works S w o t L) :
    ∃ K, order R A pay (σ,t,L) (σ,halve t,K) τ ∧ Works S w o (halve t) K := by
  obtain ⟨p,z,r,m,l,a₀⟩ := D₀.plan v u
  obtain ⟨y,b,f,b₀,c,s⟩ := D₀.supply t v p L u.1 m l
  obtain ⟨K,k,g,a₁,a₂,a₃⟩ := close D₀.dag.toDAG v D₀.int u.1 D₀.valid r s l
  refine ⟨K,⟨decide_eq_true v,D₀.pos,p,y,b,_,(σ.1.2.2,0,K),z,f,b₀,?_,played_le.trans c,rfl⟩,
    a₀ D₀.valid g a₁ a₂ a₃⟩
  rw [D₀.shape] at k ⊢;exact k

theorem initial : Works S w o (startRate (size σ)) blank := by
  refine ⟨fun i _ f => (f rfl).elim,?_⟩
  by_cases g : S = ∅
  · simp [g,rest,load]
  obtain ⟨i,v⟩ := nonempty_iff_ne_empty.mpr g
  have p : 0 < total S w o := sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨i,v,Results.positive D₀.dag.toDAG v⟩
  have l : 4*(size σ*size σ) ≤ startRate (size σ) := Nat.le_succ _
  exact (load_mono (filter_subset ..)).trans (D₀.int.weight.trans
    (l.trans (Nat.le_mul_of_pos_right _ (by omega))))
end Ready


end NR15.Sponsor
