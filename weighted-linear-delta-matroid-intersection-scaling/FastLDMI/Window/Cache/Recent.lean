import FastLDMI.Window.Cache.Budget

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

omit [Fintype V] in
theorem Best.union {I : Type} {v : I → ℕ} {x y : Option (V × I)}
    {A B U : V × I → Prop} (e : Best g v A x) (r : Best g v B y)
    (b : ∀ i, U i ↔ A i ∨ B i) (p : Function.Injective g) :
    Best g v U (preferred g v v x y) := by
  have u : Insert g v v A B U := by
    refine ⟨fun i a => (b _).mpr (.inr a),
      fun i a => .inl ⟨(b _).mpr (.inl a),rfl⟩,?_⟩
    intro i a
    exact ((b _).mp a).imp (fun z => ⟨_,z,le_rfl,fun _ => le_rfl⟩)
      (fun z => ⟨_,z,le_rfl,fun _ => le_rfl⟩)
  exact u.join p e r

def rightOf (s : State V K) (D : Data V K) (P : Finset V) (n : ℕ)
    (e : V × Option V) :=
  e.1 ∈ P ∧ n < s.rank e.2 ∧ s.row D e.2 e.1 ≠ 0

def paired (q : V → ℤ) (s : State V K) (n : ℕ) (i : V) :=
  (univ : Finset V).filter fun j => n < s.stamp j ∧ q i = -q j

namespace Desk

def recent (d : Desk V K) (p : Keys V) (i : V) (n : ℕ) :=
  let l := d.tape.lookup p i
  let w := popAfter d.stamp n l
  (⟨w.value,w.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.read,.read,.read,.jump,.read,.write]⟩ : Result (List V))

theorem Plays.recent (v : d.Plays D s R p) (k : ExactKeys p q) (i : V) (n : ℕ) :
    let l := d.recent p i n
    l.value.Pairwise (fun i j => s.stamp j < s.stamp i) ∧
      l.value.toFinset = paired q s n i ∧ l.value.length = (paired q s n i).card ∧
      l.cost ≤ 23+15*(paired q s n i).card := by
  have a := v.tape.order.sublist (v.tape.sub i)
  obtain ⟨x,c⟩ := pop_ok _ n a
  let l := popAfter s.stamp n (d.tape.lookup p i)
  have y : l.value.Pairwise (fun i j => s.stamp j < s.stamp i) := by
    unfold l; rw [x];exact a.filter _
  have g : l.value.toFinset = paired q s n i := by
    ext j
    simp only [l,x,List.mem_toFinset,List.mem_filter,v.tape.contact k,decide_eq_true_eq,
      paired,Finset.mem_filter,mem_univ,true_and]
    omega
  have m : l.value.length = (paired q s n i).card := by
    rw [← g,List.toFinset_card_of_nodup]
    exact y.imp (by rintro i j k rfl;exact lt_irrefl _ k)
  simp only [Desk.recent,v.stamp,steps,List.length_nil,List.length_cons]
  refine ⟨y,g,m,?_⟩
  rw [← m]
  unfold l; omega

end Desk

end
end FastLDMI.Gliding
