import FastLDMI.Window.Warm.Register

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}

namespace Marks
variable {u : Marks V}

def extend [DecidableEq K] (u : Marks V) (d : Desk V K) (z : Trace V)
    (m : V → V) (f : V → K) (i : V) (k : ℕ) :=
  let l := popAfter d.stamp k d.tape.log
  let y := u.register d z m f i l.value
  (⟨y.value,l.cost+y.cost+steps [.read,.read,.read,.read,.jump,.read,.write,
      .read,.read,.read,.read,.read,.read,.read,.jump,.read,.write]⟩ : Result (Marks V))

theorem extend_ok [DecidableEq K] (e : F = z.roster E f T)
    (x : d.Plays D t R p) (v : Persists s t) (y : F.Ready D)
    (h : F.Phase s n P u.slot u.rep) (a : F.FirstUp n i)
    (w : Settled M t (P ∪ F.grant i)) (b : s.Valid M) :
    let r := u.extend d z E.hub f i s.last
    F.Phase t (F.stamp i) (P ∪ F.grant i) r.value.slot r.value.rep ∧
      F.Slice s t i u.slot r.value.slot ∧ size s ≤ size t ∧
      r.cost ≤ 200*(size t-size s+1) := by
  let l := popAfter d.stamp s.last d.tape.log
  obtain ⟨g,o⟩ := x.strip v b
  change Strip s t l.value at g
  have k (j) : (peek d z E.hub f i j).value = true ↔ t.readout (F.read i) j ≠ 0 := by
    simp only [peek,x.side,x.coeff,decide_eq_true_eq,e];rfl
  obtain ⟨m,w₀⟩ := mark_ok k (κ := 72) (fun _ => le_rfl) g.sorted
  have d₁ := u.put g b v i F
  have d₂ := u.chosen g v y h a w m
  have r₁ := h.advance v a d₁ d₂ y b w
  have g₁ : z.stamp i = F.stamp i := by rw [e]; rfl
  have t₀ := Desk.patch_cost (f := writeSlot (F.stamp i)) (κ := 2)
    (fun _ _ => le_rfl) l.value u.slot
  have e₀ := g.len
  change l.cost ≤ _ at o
  simp only [extend,register,steps,List.length_nil,List.length_cons,g₁]
  refine ⟨r₁,d₁,by omega,?_⟩
  unfold l at *
  omega

end Marks

end
end FastLDMI.Gliding
