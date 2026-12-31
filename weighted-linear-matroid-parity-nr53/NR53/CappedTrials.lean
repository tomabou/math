import NR53.SetClock

/-! Stop a clock early. A returned trial is exact whenever the
minimum is below the supplied cutoff, even if other realizations
cost strictly more. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Trials
open Skew Skew.Hubs Wedge
variable {F : Type} [Field F] [DecidableEq F] {x : Block F} {i : ℕ} {P : ℤ → Prop}

theorem truncated {t M : ℕ} {r w : ℤ}
    (a : i < x.1.1) (m : Bid (costs x) x.2.2.2.1 (trial x i) w)
    (h : Jump P t r w) (n : -(M:ℤ) ≤ r) (d : M+x.2.2.2.2+2 ≤ t) :
    Good (fun u => P u ∧ u ≤ x.2.2.2.2) (report x i) := by
  obtain ⟨j,b,_⟩ := m.2
  obtain ⟨y,e,q⟩ := at_row a (fun v => b (congrFun v _))
  rw [report,tab_in _ _ a,cell]
  simp only [q.unique m,y,decide_true,e,Bool.true_and,decide_eq_true_eq]
  split
  next u =>
    have f : P w := h.or_best.resolve_left (by omega)
    exact ⟨iff_of_true rfl ⟨w,f,u⟩,fun _ => ⟨⟨f,u⟩,fun _ m => h.lower _ m.1⟩⟩
  next u =>
    refine ⟨iff_of_false Bool.false_ne_true ?_,fun z => (Bool.false_ne_true z).elim⟩
    rintro ⟨v,m,e⟩
    exact u ((h.lower _ m).trans e)

end NR53.Trials
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x x' : Packet F} {a : Desk F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}

variable {v : Fin n → F} {r u : ℤ}
variable {L M k : ℕ}

theorem read_capped [Fintype H] (q : OnRoot R x.1) (d : Guarded x.1 n)
    (m : Sound R x.1 P) (b : k < x.2.1)
    (low : ∀ i, trialRow n x k i ≠ 0 → -(M:ℤ) ≤ evalAt n x.1.1.2 i - x.1.2.1)
    (duration : M+L+2 ≤ x.1.2.2.1) :
    Trials.Good (fun u => fees R P (trialRow n x k) u ∧ u ≤ L) (readAll x L k) := by
  have j := complete (x := x) q d
  have h : k < (endBlock n L (finish x)).1.1 := by
    change k < (finish x).2.1
    rwa [j.done.2]
  rw [readAll,q.data.length]
  by_cases e : trialRow n x k = 0
  · exact Trials.blank h (j.zero b e) (fun _ t => zero_fees e _ t.1)
  obtain ⟨r,a⟩ := bid_exists (evalAt n x.1.1.2) x.1.2.1 e
  obtain ⟨u,v,l⟩ := j.transport b m a
  obtain ⟨i,y,f⟩ := a.2
  exact Trials.truncated h v l ((low i y).trans f.ge) duration

end NR53.Front
