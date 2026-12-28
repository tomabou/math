import GMP.Near.Cascade.Directory.Code

/-!
# Charging postorder work to appended records

The local bound includes the two loop control steps. The length
term telescopes over the single shared page.
-/

namespace GMP.Near.Cascade.Directory

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode

variable {F : Type} [Field F] [DecidableEq F]
  {z : Context} {R K i A B : ℕ} {w : State} {p : Merge.Job → Run Merge.Page}

def Paid (C : ℕ) (w : State) (v : Run State) :=
  v.2+2+C*w.1.size ≤ C*(v.1.1.size+1)

theorem paid {a c k s : ℕ} (t : a ≤ A) (v : c ≤ B*(k+1)) :
    a+(0+(c+1+1)+1)+1+2+(A+B+6)*s ≤ (A+B+6)*(s+k+1) := by
  rw [Nat.mul_add (A+B+6) (s+k),Nat.mul_add (A+B+6),Nat.mul_one]
  rw [Nat.mul_succ] at v
  have := Nat.mul_le_mul_right k (show B ≤ A+B+6 by omega)
  omega

theorem tick_off (q : Formula F header) (off : enabled z i ≠ true)
    (cost : (q.run (i,z,w)).2 ≤ A) :
    (tick q p i z w).1 = w ∧ Paid (A+B+6) w (tick q p i z w) := by
  simp only [Paid,tick,Cost.bind,q.value,dispatch,branch,ret,header,ite_eq_right off]
  rw [Nat.mul_succ]
  exact ⟨trivial,by omega⟩

theorem tick_on (q : Formula F header) (yes : enabled z i = true)
    (cost : (q.run (i,z,w)).2 ≤ A)
    (run : let y := p (plan z w.2 (focus z i),w.1)
      Merge.Done (plan z w.2 (focus z i)) w.1 y.1 ∧
        y.2 ≤ B*(Merge.count (plan z w.2 (focus z i))+1)) :
    (tick q p i z w).1 = commit z w (focus z i) (p (plan z w.2 (focus z i),w.1)).1 ∧
      Paid (A+B+6) w (tick q p i z w) := by
  have costEq : (tick q p i z w).2 =
      (q.run (i,z,w)).2 + (0+((p (plan z w.2 (focus z i),w.1)).2+1+1)+1)+1 := by
    simp only [tick,Cost.bind,q.value,dispatch,branch,ret,header,ite_eq_left yes]
    rfl
  have done : (tick q p i z w).1 =
      commit z w (focus z i) (p (plan z w.2 (focus z i),w.1)).1 := by
    simp only [tick,Cost.bind,q.value,dispatch,branch,ret,header,ite_eq_left yes]
    rfl
  refine ⟨done,?_⟩
  rw [Paid,costEq,done,commit]
  dsimp only
  rw [run.1.size]
  exact paid cost run.2

theorem tick_spec (q : Formula F header)
    (run : ∀ (x : Merge.Source) a, Merge.Good x a →
      let b := p (x,a)
      Merge.Done x a b.1 ∧ b.2 ≤ B*(Merge.count x+1))
    (cost : ∀ x, (q.run x).2 ≤ A) (h : Ready z R K) (hi : i < z.L)
    (old : Progress z K i w) :
    let v := tick q p i z w
    Progress z K (i+1) v.1 ∧ Paid (A+B+6) w v := by
  by_cases yes : enabled z i = true
  · have now := h.at_slot hi yes
    have built := run _ _ (old.good h now)
    obtain ⟨eq,charge⟩ := tick_on q yes (cost _) built
    exact ⟨eq.symm ▸ old.commit h now built.1,charge⟩
  obtain ⟨eq,charge⟩ := tick_off (p := p) (B := B) q yes (cost (i,z,w))
  exact ⟨eq.symm ▸ old.skip h yes,charge⟩

theorem body_spec (F : Type) [Field F] [DecidableEq F] :
    ∃ C : ℕ, ∀ z R K i w, Ready z R K → i < z.L → Progress z K i w →
      let v := body F i z w
      Progress z K (i+1) v.1 ∧ Paid C w v := by
  obtain ⟨A,cost⟩ := (headerFormula (F := F)).bounded
  obtain ⟨B,run⟩ := Merge.run_spec F
  exact ⟨A+B+6,fun _ _ _ _ _ => tick_spec headerFormula run cost⟩

end GMP.Near.Cascade.Directory
