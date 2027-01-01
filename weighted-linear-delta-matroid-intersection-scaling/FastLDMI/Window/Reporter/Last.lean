import FastLDMI.Window.Reporter.Bank

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Reporter
open Patch Foil DTree
open MM (Result)
open Star Scan Polar.Bundle Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {C J' : Finset V}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}
  {z₁ : Trace (H V)} {a₀ : Clerk (H V) K} {r : H V → ℕ} {α : H V} {H₀ : Index (H V)}
def maximum (m : V → V) (r : H V → ℕ) (h : V) : List V → Result V
  | [] => ⟨h,steps [.read,.jump,.read]⟩
  | i::l =>
    let a := maximum m r h l
    ⟨if m i = h ∧ r (inl a.value) ≤ r (inl i) then i else a.value,
      a.cost + steps [
        .read,.jump,.read,.read,.read,.read,.read,.read,.read,.jump,
        .read,.write,.read,.read,.write,.read,.read,.jump,.read,.write]⟩

theorem maximum_ok (r : H V → ℕ) (e : m h = h) (l : List V) :
    let y := maximum m r h l
    m y.value = h ∧ (∀ j ∈ l, m j = h → r (inl j) ≤ r (inl y.value)) ∧
      y.cost = 3+20*l.length := by
  induction l with
  | nil => exact ⟨e,by simp,rfl⟩
  | cons i l ih =>
    obtain ⟨a,u,w⟩ := ih
    simp only [maximum,List.length_cons,w,steps,List.length_cons,List.length_nil]
    refine ⟨?_,?_,by omega⟩
    · split;exact (by assumption : _ ∧ _).1;exact a
    intro j t p
    split
    · rename_i q
      rcases List.mem_cons.mp t with rfl|t
      · exact le_rfl
      exact (u j t p).trans q.2
    rename_i q
    rcases List.mem_cons.mp t with rfl|t
    · exact le_of_not_ge fun s => q ⟨p,s⟩
    exact u j t p

theorem picked (v : Axis V) (e : m h = h) (y : Crown.Major (family m h) σ E)
    (t : suffix order.idxOf (family m h) E) :
    let k := (maximum m (rank order) h v.indices).value
    k ∈ E ∧ (Crown.part (family m h) σ k = E) := by
  obtain ⟨a,b,_⟩ := maximum_ok (rank order) e v.indices
  obtain ⟨i,p,w⟩ := y.child
  have l : i ∈ E := w ▸ Crown.nonempty p
  have g := t.2 _ l _ (family_mem.mpr a) (b i (v.contains i) (family_mem.mp p))
  exact ⟨g,y.of_mem g⟩

def vector (v : Axis (H V)) (m : V → V) (q : V → ℤ) (d : Decision V K) :=
  Spool.fill v fun i => (⟨match i with
    | inl j => if q (m j) = q j then -d.rate j else 0
    | inr _ => 0,steps [
      .read,.jump,.read,.read,.read,.read,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.read,.mul,.write]⟩ : Result K)

theorem vector_ok (v : Axis (H V)) (x : Store V K) :
    (vector v x.m x.q (undo x)).value = drift x ∧
      (vector v x.m x.q (undo x)).cost ≤ 7+v.len*25 :=
  Spool.fill_ok v _ _ (n:=20) (by rintro (i|i) <;> rfl) (fun _ => le_rfl)

end Reporter

end
end FastLDMI.Gliding
