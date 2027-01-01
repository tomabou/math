import FastLDMI.Window.Flight.Passage

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Flight
open Patch Foil DTree Total Watch Ride Canopy
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D : Decision V K} {order : List V} {κ : ℕ}
  {z₁ : Trace (H V)} {r : H V → ℕ} {α : H V}
  {E E' : Data (H V) K} {a a' : Papers (H V) K} {s s₀ : State (H V) K}
  {p : Keys (H V)} {g : Notebook (H V) K} {U : Sheet (H V) K}
  {τ τ' : Carry.Ledger V K} {β : MM.Bank} {ε γ : ℝ} {N : ℕ} {o : Setup P Y x L t c θ}
  {J₀ : Result (ResultOf V K)}

variable {y₀ y₁ : Cab V K}

variable {a₀ k₀ k₁ : ℕ} {W : Polar.Change V K}variable {u₁ u₂ : Session.Capsule V K}
variable {out out' : Output V K} {a₁ : Layering.View V K} {fee : ℕ}

open Numeric.Dispatch

def concat (a b : Output V K) : Output V K :=
  (a.1+b.1,b.2.1,Layering.combine a.2.2 b.2.2)

theorem Finished.join (p : Finished P Y R t c θ x L n b k₀ out)
    (r : out.1 = b) (s : b ≤ d) {W : Polar.Change V K} (a : Matrix V V K)
    (u : Path P Y R t c θ x L out.1 out.2.1 W a) (h : Action a k₀ out.2.2)
    (q : Finished P Y R t (c-b) (θ-b) out.2.1 W n (d-b) k₁ out') :
    Finished P Y R t c θ x L n d (k₀+k₁+5) (concat out out') := by
  subst b
  obtain ⟨m,e,g,M,B,v,f⟩ := q
  refine ⟨show out.1+out'.1 ≤ d by omega,?_,g,M,_,u.join v,h.join f⟩
  rcases e with e|⟨y,H,A,y',w⟩
  · exact .inl (show out.1+out'.1 = d by omega)
  exact .inr ⟨_,_,_,u.join y',w⟩

theorem Finished.start (p : Finished P Y R t c θ x L n b k₀ out)
    (e : PermitAll P Y R t c θ x L n d) (r : out.1 = b) (s : b ≤ d) :
    ∃ M A, Path P Y R t c θ x L out.1 out.2.1 M A ∧ Action A k₀ out.2.2 ∧
      PermitAll P Y R t (c-b) (θ-b) out.2.1 M n (d-b) := by
  subst b
  obtain ⟨M,A,q,h⟩ := p.history
  exact ⟨M,A,q,h,e.suffix q p.normal (Nat.add_sub_of_le s).le⟩

def runs (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) : ℕ → ℤ → ℕ → Store V K → Result (Output V K)
  | 0,c,d,x =>
    let a := bySize v β mate owner F t c d x
    ⟨a.value,a.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write]⟩
  | k+1,c,d,x =>
    let m := min d (v.len+1)
    let a := bySize v β mate owner F t c m x
    let g := steps [
      .read,.jump,.read,.read,.read,.add,.jump,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.add,.add,.add,.read,.read,.read,
      .read,.read,.read,.read,.read,.write,.write,.write,.write,.write]
    if a.value.1 = m ∧ m < d then
      let z := runs v β mate owner F t k (c-m) (d-m) a.value.2.1
      ⟨concat a.value z.value,a.cost+z.cost+g⟩
    else ⟨a.value,a.cost+g⟩

end Flight

end
end FastLDMI.Gliding
