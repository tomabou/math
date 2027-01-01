import FastLDMI.Platter.Step

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L A : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {H D : Finset V}
    {Y Y₀ W : Badge.Info V K} {z : V → Spoke.Cell V K}
    {N M R γ b c t n f g w a₀ : ℕ} {ε : ℝ} {useTies : Bool}
    {e : Fin b → V} {idx : V → Fin b} {v : Axis V} {l : List V}
variable {y y' : State V K} {a : Record (Fin b) K}
variable {d : Plan ε V K}
    [DecidableEq K]

def cycle (d : Plan ε V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (H : Finset V) (l : List V) (y : State V K) :=
  roll l ref y (step d π mate X z H)

variable (s : Scene d M γ f t c g w P X L Y₀ z) (π : V ≃ Fin d.axis.len)
include s

theorem sweep (a : l.Nodup) (b : l.toFinset ⊆ sons univ X.m)
    (r : Kept P X L Y₀ γ (d.high g X.m) ∅ y) :
    (cycle d π P.mate X z (d.high g X.m) l y).Ensures
      (Kept P X L Y₀ γ (d.high g X.m) l.toFinset)
      (3+∑ i ∈ l.toFinset, due d γ f t c w X.m i) := by
  induction l with
  | nil =>
    simp only [List.toFinset_nil,sum_empty]
    exact ⟨r,le_rfl⟩
  | cons i l ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp a
    rw [List.toFinset_cons] at b
    have v := b (mem_insert_self i _)
    have p := ih t (fun j k => b (mem_insert_of_mem k))
    have h : i ∉ l.toFinset := by simpa using n
    have q := step_ok s π v h p.1
    rw [List.toFinset_cons,sum_insert h]
    refine ⟨q.1,?_⟩
    let u := cycle d π P.mate X z (d.high g X.m) l y
    change 4+1+1+u.time+1+(step d π P.mate X z (d.high g X.m) i u.val).time ≤ _
    have y' : u.time ≤ _ := p.2
    have u' : (step d π P.mate X z (d.high g X.m) i u.val).time ≤ _ := q.2
    have z := enough s v
    omega

def final (P : Input V K) (X : Store V K) (L : Matrix V V K)
    (Y₀ : Badge.Info V K) (γ : ℕ) (H : Finset V) (y : State V K) :=
  Kept P X L Y₀ γ H (sons univ X.m) y

theorem cycle_ok (a : l.Nodup) (b : l.toFinset = sons univ X.m)
    (r : Kept P X L Y₀ γ (d.high g X.m) ∅ y) :
    (cycle d π P.mate X z (d.high g X.m) l y).Ensures
      (final P X L Y₀ γ (d.high g X.m))
      (3+d.fee γ f t c w d.axis.len) := by
  have p := sweep s π a b.le r
  have z : Surface P (Isle.inside univ) X.toBed L := by rw [all_eq];exact s.forest.toSurface
  simp only [b,due,Plan.fee,← sum_mul,← mul_sum,partition z,card_univ] at p
  rw [Plan.fee,Axis.length_eq]
  exact p

end
end FastLDMI.Platter
