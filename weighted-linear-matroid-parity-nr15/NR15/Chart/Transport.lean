import NR15.Chart.Spin
import NR53.FleetSide

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open NR53.Wedge NR53.Wedge.Spin.Fold NR53.Phys
variable {q : Fin n → F × F} {xs : List (Slip F (Fin n))}
    {μ : Fin n → Fin n} {i : Fin n} {f : Fin n → F}

open NR53.Front NR53.Branched.Reduce NR53.Branched.Reduce.Peel
variable [DecidableEq F] {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {w : Fin p → ℤ} {L : Prices r h}
  {α : Spin.Structure (Fin n)} {m₀ : Bool} {t : Replace.Packet F}
  {D₀ : Marks F} {q₀ : Fin n → ℤ} {E : Change F p}
  {t₀ : Reduce.Peel.State F}


open NR53.Phase
theorem Recorded.pivot (h : Recorded A J a x D₀) (b : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    Recorded A K (a.restrict e.sub) (replace (revision n r p v l u x)) D₀ := by
  obtain ⟨U,k,m⟩ := h
  obtain ⟨M,s,m₀,q,_⟩ := b.form
  obtain ⟨N,z,y,_⟩ := m₀.pivot b.cost e
  have a₀ := b.names.valid b.mask c m₀ q e
  have p₀ : Tier.Pivot M N (a.used (J ∆ K) T) := by
    have eq : Tier.Pivot M N (a.used (J ∆ K) T).reverse :=
      z.equations m₀.alt a₀.nodup a₀.legal
    simpa only [Tier.Pivot,List.mem_reverse] using eq
  rw [same_board q] at m
  have rt : Retains a (a.restrict e.sub) id :=
    ⟨Function.injective_id,e.sub,fun _ => rfl,fun _ => rfl⟩
  have f := m.pivot rt p₀
  rw [symmDiff_symmDiff_cancel_left] at f
  refine ⟨U,k,?_⟩
  rw [same_board (x:=replace (revision n r p v l u x)) (Flip.correct a₀ z y.alt)]
  exact f

theorem Balance.sub {e : Fin m ↪ Fin n} {b : Layout p S m} (h : Balance A J a B)
    (t : Retains a b e) : Balance A J b (B.submatrix e e) := by
  intro z w
  have s := h (embed e z) fun i l k => t.support w _ l (fun j => by rw [t.stays];exact k _)
  have g : (B *ᵥ embed e z) ∘ a.leg = ((B.submatrix e e) *ᵥ z) ∘ b.leg := by
    rw [← Trace.action_sub]
    funext i
    simp only [Function.comp_apply,t.pairs]
  have v : units a (B *ᵥ embed e z) = units b ((B.submatrix e e) *ᵥ z) := by
    rw [← Trace.action_sub]
    funext i
    by_cases d : i ∈ S <;> simp [units,d,t.stays]
  rwa [g,v,t.axes] at s

open Restart
variable {τ : Reprice.Task (Ordinary.Name p S) m}
theorem Balance.omitAux (h : Balance A J (layout τ) D)
    {D' : Matrix (Fin m) (Fin m) F}
    (r : ∀ i j, ¬dummyRow τ i → ¬dummyRow τ j → D' i j = D i j) :
    Balance A J (layout τ) D' := by
  intro z w
  have g (i) (u : ¬dummyRow τ i) : (D' *ᵥ z) i = (D *ᵥ z) i := by
    simp only [mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases k : dummyRow τ j
    · have c : z j = 0 := w j (fun l e => real_active τ ⟨l,e.symm⟩ k)
        (fun l e => unit_active τ l (by rw [e] at k;exact k))
      rw [c,mul_zero,mul_zero]
    rw [r _ _ u k]
  have f : (D' *ᵥ z) ∘ (layout τ).leg = (D *ᵥ z) ∘ (layout τ).leg :=
    funext fun i => g _ (real_active τ ⟨i,rfl⟩)
  have k : units (layout τ) (D' *ᵥ z) = units (layout τ) (D *ᵥ z) := by
    funext i
    by_cases o : i ∈ S
    · simp only [units,dite_eq_left o]
      exact g _ (unit_active τ _)
    simp [units,o]
  rw [f,k]
  exact h z w

end NR15.Chart
