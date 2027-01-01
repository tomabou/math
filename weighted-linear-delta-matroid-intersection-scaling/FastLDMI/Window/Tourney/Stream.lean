import FastLDMI.Window.Tourney.Discover

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Tourney
open MM (Result)
open Arms.Dag (steps)
variable {V : Type} [DecidableEq V]
  {A B C : Finset (V × V)} {q : V → ℤ} {i j k : V}
  {s t : List V} {r h : V × V} {a b n d : ℕ}
  {u l : ℤ} {z : Option (V × V)} {g : V → V → Result ℤ}
variable {x y : Heap V}

variable {test : V × V → Result Bool}

variable [Fintype V] {p p' : V → Result Bool} {F G : Finset V} {v : Axis V}

def Chooses (p : V → Result Bool) (F : Finset V) :=
  (∀ i, (p i).value ↔ i ∈ F) ∧ ∀ i, (p i).cost ≤ 40

def stream (v : Axis V) (p : V → Result Bool) (q : V → ℤ) :=
  let k := Session.Add.choose p v.indices
  let h := Gliding.sort q k.value
  (⟨h.value,k.cost+h.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (List V))

theorem stream_ok (v : Axis V) (e : Chooses p F) (q : V → ℤ) :
    let k := stream v p q
    (∀ i, i ∈ k.value ↔ i ∈ F) ∧ k.value.Nodup ∧ Asc q k.value ∧
    k.value.length ≤ v.len ∧ k.cost ≤ 200*(v.len.log2+1)*(v.len+1) := by
  obtain ⟨h,a,r,w⟩ := Session.Add.choose_ok v F p e.1 e.2
  obtain ⟨⟨x,y⟩,j⟩ := Gliding.sort_ok q (Session.Add.choose p v.indices).value
  have d : (Session.Add.choose p v.indices).value.length ≤ v.len := by
    rw [r,v.length_eq];exact card_le_univ _
  have t₀ : (Session.Add.choose p v.indices).value.length.log2 ≤ v.len.log2 := by
    simpa only [← Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) d
  have t₁ : 110*((Session.Add.choose p v.indices).value.length.log2+1)*
      (Session.Add.choose p v.indices).value.length ≤ 110*(v.len.log2+1)*v.len := by
    gcongr
  refine ⟨fun i => x.mem_iff.trans (h i),x.nodup_iff.mpr a,y,x.length_eq.trans_le d,?_⟩
  dsimp only [stream,steps,List.length_cons,List.length_nil]
  ring_nf at t₁ j ⊢
  omega

end Tourney

end
end FastLDMI.Gliding
