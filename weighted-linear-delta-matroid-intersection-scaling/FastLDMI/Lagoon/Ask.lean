import FastLDMI.Lagoon.Correct

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Lagoon
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin
open Global.Finder
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}

variable {ρ : Seat a → K} {ξ : Stop V n → K}

variable {Q : V → ℤ} {e : Stop V n}

variable {W : Heap a n V K} {u : Event a n V K}
    {z : Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M W}

variable {U : Type} [Fintype U] [DecidableEq U] {ι : U → V} {π : V → U}
    {price : U → ℤ} {S : Slots U} {i₀ j₁ k₀ p₀ : U} {x₀ y₀ : U → K}
    {c₀ : ℕ → ℤ} {D : List (Jet.Rod U K)} {w₀ : Axis U}

variable {g₀ : Place S price ι π δ l Q} {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}
    {e₀ : ∀ j, Fen.colored price (c₀ j) (Fen.roots ι (Basin.place p v) j)}
    {E : List (Event a n V K)}

open Crag Reef
variable {P₁ R₁ : List (Event a n V K)} {v₁ : Event a n V K}
    {k₁ : Ink U V K} {T₁ : List (Ink U V K)}

variable {pos : page true B A N p W = P₁ ++ u :: R₁}
    {mark : Cay.name π k₀ p₀ W.1 u = some i₀}


def draw (d : Axis V) (p : V) (L : List (TF.Entry V K)) (o : Many.Extended.Reply V K)
    (u : Event a n V K) : Pull V := fun _ => Cove.unpack d p L o u

def search (d : Axis V) (p : V) (L : List (TF.Entry V K)) (o : Many.Extended.Reply V K)
    (E : List (Event a n V K)) (g : V → K) : Pulse (Option (Pull V)) := do
  let u ← Cove.sense d p L o g E
  Pulse.cases u (fun _ => Pulse.ref none) fun v => do
    let y ← Pulse.ref (draw d p L o v)
    Pulse.ref (some y)

include z
theorem search_ok (k₀ p₀ : U) (b : blank (erased δ m A.zone) g) :
    (search d p (flat N) o (page false B A N p W) g).Ensures
      (Crag.Answer (frame S price k₀ p₀ ι π δ m h B H l) A g (Cove.rate k c*(r.length+1)*(d.len+1)))
      (Cove.rate k c*(d.len+1)) := by
  obtain ⟨x,y⟩ := Cove.sense_ok (z:=z) g false b
  simp only [search,Pulse.Ensures,Pulse.bind_val,Pulse.bind_time]
  generalize eq : (Cove.sense d p (flat N) o g (page false B A N p W)).val = t' at *
  cases t' with
  | none =>
    exact ⟨z.relay.quiet x,by
      simp only [Pulse.cases,Pulse.ref_time]
      unfold Cove.rate;unfold Cove.senseFee at y;ring_nf at y ⊢;omega⟩
  | some u =>
    have f : First (sig p v F g) u (page false B A N p W) := x
    obtain ⟨i,j⟩ := Cove.unpack_ok (z:=z) f
    refine ⟨⟨?_,j⟩,?_⟩
    · change Best H l h B A g (Cove.unpack d p (flat N) o u).val
      rw [i]
      exact (z.relay.checked f (standardOrder (a+2))).1
    simp only [Pulse.cases,Pulse.ref_time,Pulse.bind_time]
    unfold Cove.rate;unfold Cove.senseFee at y;ring_nf at y ⊢;omega


end
end FastLDMI.Lagoon
