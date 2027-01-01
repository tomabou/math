import FastLDMI.Repair.Reindex

/-! # Transporting a witness of the tight score bound -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arbor
open Polar
noncomputable section
variable {V K U W : Type} [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [Fintype W] [DecidableEq W] {P Q : Input V K} {C : V → Prop}
  {e : U → V} {f : W → V} {q r : V → ℤ} {L M : Matrix V V K} {D : Finset V}

variable (p : U ≃ W) (g : ∀ i, f (p i) = e i)
include g

theorem graph_reindex (K : Type) [Field K] (D : Finset V) :
    (graph (partOf f D) (0 : Matrix W W K)).submatrix (both p) p =
      graph (partOf e D) 0 := by
  ext (i|i) j <;> simp [graph,stack,Polar.put,both,one_apply,g]

theorem state_reindex :
    ((P.reserve f q L).state (partOf f D)).submatrix (both p) p =
      (P.reserve e q L).state (partOf e D) := by
  unfold Table.state Input.reserve Input.tile
  dsimp only
  rw [← submatrix_mul_equiv _ _ _ (both p),screen_reindex,graph_reindex p g]
  simp only [submatrix_submatrix,show f ∘ p = e from funext g]

theorem shows_reindex {J : Finset W}
    (h : Shows ((P.reserve f q L).state (partOf f D)) J) :
    Shows ((P.reserve e q L).state (partOf e D)) (partOf p J) := by
  rw [← state_reindex p g]
  have a (i : U) : both p (spot (partOf p J) i) = spot J (p i) := by
    by_cases v : p i ∈ J <;> simp [both,spot,v]
  have b (Z : Rep W K) :
      upper (partOf p J) (Z.submatrix (both p) p) = (upper J Z).submatrix p p := by
    ext; simp [upper,a]
  rw [Shows,b,det_submatrix_equiv_self]; exact h

theorem cost_reindex (q : V → ℤ) {J : Finset W} {A : Finset U}
    (h : ∀ i, i ∈ A ↔ p i ∈ J) : cost (q ∘ e) A = cost (q ∘ f) J := by
  apply sum_bij (fun i _ => p i) (fun i v => (h i).mp v)
    (fun _ _ _ _ x => p.injective x)
  · intro j y; obtain ⟨i,rfl⟩ := p.surjective j; exact ⟨i,(h i).mpr y,rfl⟩
  exact fun i _ => (congrArg q (g i)).symm

theorem attained_reindex (a : (P.reserve e q L).Safe)
    (z : (P.reserve f q L).Attains (partOf f D)) :
    (P.reserve e q L).Attains (partOf e D) := by
  obtain ⟨b,R,k⟩ := z
  obtain ⟨J,w⟩ := k.plane.chart
  obtain ⟨v,t⟩ := (Layer.test k _).mp w
  have m : (P.reserve e q L).legal (partOf e D) := by
    intro i d
    obtain ⟨j,n,u⟩ := b (p i) (by simpa [g] using d)
    obtain ⟨j,rfl⟩ := p.surjective j
    exact ⟨j,by simpa [g] using n,by simpa [g] using u⟩
  have y := cost_reindex p g (P.toll q) (A:=partOf e D) (J:=partOf f D)
    (fun i => by simp [g])
  have l := cost_reindex p g q (A:=partOf p J) (J:=J) (fun i => partOf_mem)
  rw [score_eq,Table.cap] at t
  change 2 * cost (q ∘ f) J - _ = 2 * cost (P.toll q ∘ f) (partOf f D) - _ at t
  have eq : cost (P.reserve e q L).q (partOf p J) =
      (P.reserve e q L).fee (partOf e D) :=
    l.trans ((show cost (q ∘ f) J = cost (P.toll q ∘ f) (partOf f D) by omega).trans y.symm)
  obtain ⟨S,s,_⟩ := (a.equality m _).mpr ⟨shows_reindex p g v,eq⟩
  exact ⟨m,S,s⟩

omit g in
theorem across (a : Span C e) (b : Span C f) (u : (P.reserve e q L).Safe)
    (z : (P.reserve f q L).Attains (partOf f D)) :
    (P.reserve e q L).Attains (partOf e D) := by
  obtain ⟨p,g⟩ := a.equiv b
  exact attained_reindex p g u z

end
end FastLDMI.Arbor
