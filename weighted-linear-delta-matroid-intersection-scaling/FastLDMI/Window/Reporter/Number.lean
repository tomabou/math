import FastLDMI.Window.Carry.Settle
import FastLDMI.Window.Total.Relay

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
def rank (l : List V) : H V → ℕ
  | inl i => l.idxOf i
  | inr i => l.length + l.idxOf i

def ceiling (n : ℕ) := n+n

theorem strict (p : order.Perm v.indices) (i : V) : order.idxOf i < v.len := by
  have t := List.idxOf_lt_length_iff.mpr (p.mem_iff.mpr (v.contains i))
  rw [p.length_eq] at t
  exact t

theorem bounded (p : order.Perm v.indices) : ∀ i, rank order i < ceiling v.len := by
  have e : order.length = v.len := p.length_eq
  rintro (i|i) <;> have t := strict p i <;> simp only [rank,ceiling,e] <;> omega

theorem distinct (p : order.Perm v.indices) : Function.Injective (rank order) := by
  have w (i : V) := List.idxOf_lt_length_iff.mpr (p.mem_iff.mpr (v.contains i))
  have e (i j : V) (a : order.idxOf i = order.idxOf j) : i = j :=
    (List.idxOf_get (w i)).symm.trans
      ((congrArg order.get (Fin.ext a)).trans (List.idxOf_get (w j)))
  rintro (i|i) (j|j) h <;> simp only [rank] at h
  · exact congrArg _ (e _ _ h)
  · have := w i;omega
  · have := w j;omega
  exact congrArg _ (e _ _ (Nat.add_left_cancel h))

def place (i : V) : List V → Result ℕ
  | [] => ⟨0,steps [.read,.jump,.write]⟩
  | j::l =>
    let a := place i l
    ⟨if j = i then 0 else a.value+1,a.cost+steps [
      .read,.jump,.read,.read,.jump,.read,.read,.read,.add,.write]⟩

theorem place_ok (i : V) (l : List V) :
    (place i l).value = l.idxOf i ∧ (place i l).cost = 3+10*l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons j l ih =>
    by_cases p : j = i <;> simp [place,List.idxOf_cons,p,ih,steps] <;> omega

def number (h : Index (H V)) (n : ℕ) (l : List V) :=
  h.fill 0 fun i =>
    let a := place (Motion.erase i) l
    ⟨(match i with | inl _ => a.value | inr _ => n+a.value),
      a.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.read,.add,.write]⟩

theorem number_ok (h : Index (H V)) (p : order.Perm v.indices) :
    (number h v.len order).value = rank order ∧
      (number h v.len order).cost ≤ 50*(v.len+1)^2 := by
  have e : order.length = v.len := p.length_eq
  have t : h.len = v.len+v.len := by rw [Index.length,v.length_eq]; simp [H]
  refine And.imp_right ?_ (h.fill_spec _ _ _ ?_ (n:=13+10*v.len) ?_)
  · intro u; apply le_trans u;rw [t];ring_nf;omega
  · rintro (i|i) <;> simp [rank,Motion.erase,place_ok,e]
  intro i; simp [place_ok,steps,e];omega

end Reporter

end
end FastLDMI.Gliding
