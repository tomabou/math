import FastLDMI.Window.Warm.Build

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
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {L : List (Signed V)} {k₀ : V → ℕ}

namespace Clerk
def sumWidth (C : Clerk V K) (z : Trace V) := ∑ i, restrict z (C.width z) i
def sumOpen (C : Clerk V K) (z : Trace V) := ∑ i, restrict z (C.opened z) i
def fees (C : Clerk V K) (z : Trace V) (κ : ℕ) (q : V → ℤ) (t : State V K) :=
  ∑ i, restrict z (fee C z κ q t) i
end Clerk

namespace Notebook

theorem start (v : Index V) (o : Booked C z E D κ) (w : Priced D q c)
    (k : ExactKeys p q) (g : M.Facts) (k₀ : V → ℕ)
    (e : C.sumOpen z ≤ A) (b : Fintype.card V + C.sumWidth z ≤ B) :
    Running C z E M q c p κ A B k₀ (makeOrder v z k₀).value
      (Scan.initial D) (blank v D.hub K).value := by
  obtain ⟨x,_,_,r⟩ := order_ok v z k₀ o.ordered
  refine ⟨⟨1,∅,∅,(blank_ok v o w k g).1,?_,x,fun i t => (t (r _)).elim⟩,?_,?_⟩
  · exact fun i l m => ((o.ordered.real i l).not_ge m).elim
  · rw [events_sum]; exact (Nat.zero_add _).symm ▸ e
  rw [events_sum]; exact b

def warm (v : Index V) (C : Clerk V K) (z : Trace V) (p : Keys V) (k₀ : V → ℕ) :=
  let a := blank v C.now.hub K
  let l := makeOrder v z k₀
  let r := drain C z p k₀ l.value a.value
  (⟨r.value,a.cost+l.cost+r.cost+steps [.read,.read,.read,.read,.jump,.read,.write,
    .read,.read,.read,.jump,.read,.write,.read,.read,.read,.read,.read,.read,.jump,
    .read,.write]⟩ : Result (Notebook V K))

theorem warm_ok (v : Index V) (o : Booked C z E D κ) (w : Priced D q c)
    (k : ExactKeys p q) (g : M.Facts) (k₀ : V → ℕ)
    (e : C.sumOpen z ≤ A) (b : Fintype.card V + C.sumWidth z ≤ B) :
    let x := warm v C z p k₀
    ∃ t, Running C z E M q c p κ A B k₀ [] t x.value ∧ Evolve D (Scan.initial D) t ∧
      Progress q (Scan.initial D) t A B ∧
      x.cost ≤ 350*(v.len+1)+setupT v.len+C.fees z κ q t+
        unit κ*(v.len+v.len+1+size t+rate q (Scan.initial D) t A B) := by
  obtain ⟨_,x⟩ := blank_ok v o w k g
  obtain ⟨_,y,r,_⟩ := order_ok v z k₀ o.ordered
  obtain ⟨t,n,e₁,p,_,j⟩ := (start v o w k g k₀ e b).drain
  simp only [warm,o.now.hub,steps,List.length_nil,List.length_cons]
  refine ⟨t,n,e₁,p,?_⟩
  have s : size (Scan.initial D) = 0 := by simp [size,Scan.initial]
  rw [events_sum,r,s,Nat.sub_zero] at j
  unfold Clerk.fees
  omega

end Notebook

end
end FastLDMI.Gliding
