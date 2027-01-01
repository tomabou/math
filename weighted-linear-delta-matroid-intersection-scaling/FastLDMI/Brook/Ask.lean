import FastLDMI.Brook.Values
import FastLDMI.Crag.Search

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Brook
open Arms Polar Gale Coast Arms.TJ Shoal Crag Reef
open Global.Finder
noncomputable section

variable {U V K : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t H δ : Finset V} {Q : V → ℤ}
    {f g x y : V → K} {A : Site V K} {p u : V} {l : List V}
    {d : Axis V} {n c k j : ℕ} {i i' : Fin n} {P R L : List (Fin n)}
    {F : TF.Book V K n} {o : TJ.Extended.Reply V K}
    {ι : U → V} {π : V → U} {price : U → ℤ} {S : Slots U}
    {k₀ p₀ i₀ : U} {x₀ : U → K}
    {e₀ : Fen.Frame δ ι π} {y₀ : ∀ i, Q (ι i) = price i}
    {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}

variable {w : Built h q B A H δ m F o c}

variable [DecidableEq K]


def search (d : Axis V) (n : ℕ) (o : TJ.Extended.Reply V K) (g : V → K) :
    Pulse (Option (Pull V)) := do
  let r ← values n o g
  let v ← Crag.locate r (List.finRange n)
  Pulse.cases v (fun _ => Pulse.ref none) fun i => do
    let z ← Pulse.ref (support d o i)
    Pulse.ref (some z)

namespace Built
include w

theorem search_ok (d : Axis V) (b : blank (erased δ m A.zone) g) :
    (search d n o g).Ensures
      (Crag.Answer (Lagoon.frame S price k₀ p₀ ι π δ m h B H l) A g (rate c*(A.zone.card+1)*(d.len+1))) (rate c*(A.zone.card+1)) := by
  have y := w.values_le g
  have u := w.full.dim
  obtain ⟨a,t⟩ := Crag.locate_ok (fun i => g ⬝ᵥ F.arm i) (List.finRange n)
  rw [List.length_finRange] at t
  simp only [Pulse.Ensures,search,Pulse.bind_time,Pulse.bind_val,w.values_eq b]
  generalize e : (Crag.locate (fun i => g ⬝ᵥ F.arm i) (List.finRange n)).val = v at *
  cases v with
  | none =>
    refine ⟨w.miss (fun i => a _ (List.mem_finRange _)),?_⟩
    simp only [Pulse.cases,Pulse.ref_time,rate,←u];ring_nf at y ⊢;omega
  | some i =>
    obtain ⟨P,R,r,q,v⟩ := (show First (fun j => g ⬝ᵥ F.arm j) i (List.finRange n) from a)
    have j : F.starts g i := ⟨fun _ y => q _ (prior_fin r _ y),v⟩
    obtain ⟨x,f⟩ := w.pull d i
    refine ⟨⟨?_,f⟩,?_⟩
    · change Best H l h B A g (support d o i ()).val
      rw [x]
      exact w.best _ j
    simp only [Pulse.cases,Pulse.bind_time,Pulse.ref_time,rate,←u];ring_nf at y ⊢;omega

end Built


end
end FastLDMI.Brook
