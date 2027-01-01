import FastLDMI.TS2.Strip.Join
import FastLDMI.Arms.March

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}

abbrev Item (I V K : Type) := Site V K × Bank I V K
abbrev Work (I V K : Type) := List (Item I V K)
abbrev Lookup (I V K : Type) := I → V → Pulse (K × K)

variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

def Solved (B : Matrix V V K) (U : I → Finset V) (s : Finset V) (A : Bank I V K) :=
  ∀ q, Valid B (U q ∩ s) (A q)

structure Table (B : Matrix V V K) (A : Bank I V K) (F : Lookup I V K) : Prop where
  reads : ∀ q i, Cache.Reads (A q) (B i) (F q i).val
  fee : ∀ q i, (F q i).time ≤ 10

structure Chain (h : V → V) (B : Matrix V V K) (U : I → Finset V)
    (s : Finset V) (L : Work I V K) (t : Finset V) : Prop where
  march : March h B s (L.map Prod.fst) t
  items : ∀ X ∈ L, Solved B U X.1.zone X.2

namespace Chain

theorem step (v : Chain h B U s (X::L) t) :
    ∃ w, X.1.Active h B ∧ s = X.1.zone ∪ w ∧ Cross B X.1.zone w X.1.normal (B X.1.pivot) ∧
      Solved B U X.1.zone X.2 ∧ Chain h B U w L t := by
  have m := v.march
  rw [List.map_cons] at m
  obtain ⟨w,a,e,g,n⟩ := m.step
  exact ⟨w,a,e,g,v.items X (.head _),n,fun _ r => v.items _ (.tail _ r)⟩

theorem split (v : Chain h B U s (L++M) t) :
    ∃ w, Chain h B U s L w ∧ Chain h B U w M t := by
  have m := v.march
  rw [List.map_append] at m
  obtain ⟨w,a,b⟩ := m.split
  exact ⟨w,⟨a,fun _ r => v.items _ (List.mem_append_left _ r)⟩,
    ⟨b,fun _ r => v.items _ (List.mem_append_right _ r)⟩⟩

theorem last (v : Chain h B U s [] t) : s = t := v.march.last

theorem length (v : Chain h B U s L t) : L.length+t.card ≤ s.card := by
  induction L generalizing s with
  | nil => simp [v.last]
  | cons X L ih =>
    obtain ⟨w,a,rfl,m,_,z⟩ := v.step
    rw [List.length_cons,card_union_of_disjoint m.disjoint]
    have p := ih z
    have b := card_pos.mpr (show X.1.zone.Nonempty from ⟨_,a.mem⟩)
    omega
end Chain

theorem Solved.len (a : Solved B U s A) (q : I) : (A q).length ≤ s.card :=
  (a q).size.trans (card_le_card inter_subset_right)

end Strip

end
end FastLDMI.TS2
