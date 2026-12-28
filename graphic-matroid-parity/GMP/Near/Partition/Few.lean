import GMP.Near.Partition.Landing

/-!
# Counting rows that touch a terminal

Choosing one witnessing mark per row injects those rows into the
original tape. No assumption on distinctness of their coordinates
or on the order of the rows is needed.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Near.Sample GMP.Reduction.ArrayCode

def Touch {k : ℕ} (c : Config) (y : Layer k) (q : Code) (i : ℕ) :=
  i < y.1.size ∧ Good (y.frame c) q ∧ q.2.1 = 1 ∧
    name (y.frame c) q = (y.entry i).1.1 ∧
    Touched (y.frame c) (y.entry i).1.2.1 (arity k) q

variable {k R i j d : ℕ} {f : Bool} {c : Config} {y : Layer k} {q : Code}

theorem Prepared.few (a : Prepared c R f y)
    (S : Finset ℕ) (h : ∀ i ∈ S, Touch c y q i) : S.card ≤ c.G+c.G := by
  classical
  by_cases empty : S = ∅
  · simp [empty]
  obtain ⟨t,mem⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have atT := h t mem
  have bound := a.stored.few atT.2.1 atT.2.2.1
  have pick (i) (hi : i ∈ S) :
      ∃ j < arity k, zone (y.frame c) q (atRank (y.entry i).1.2.1 j) :=
    (h i hi).2.2.2.2
  choose! label ok hit using pick
  let point := fun i => i*arity k+label i
  have inj : Set.InjOn point ↑S := by
    intro i hi j hj eq
    have same := congrArg (fun p => p/arity k) eq
    simpa only [point,pair_div i (ok i hi),pair_div j (ok j hj)] using same
  rw [← Finset.card_image_of_injOn inj]
  apply bound
  intro r hr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨lt,_,_,owner,_⟩ := h i hi
  refine ⟨(pack_lt lt (ok i hi)).trans_eq a.stored.tokens.size.symm,?_,hit i hi⟩
  unfold point
  rw [a.stored.tokens.entry _ lt _ (ok i hi)]
  exact owner.symm

theorem by_digit (S : Finset ℕ) (a b : ℕ → ℕ) (d : ℕ)
    (range : ∀ i ∈ S, b i < d)
    (inj : ∀ i ∈ S, ∀ j ∈ S, a i = a j → b i = b j → i = j) :
    S.card ≤ (S.image a).card*d := by
  rw [← Finset.card_range d,← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun i => (a i,b i))
  · exact fun i hi => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem a hi,
      Finset.mem_range.mpr (range i hi)⟩
  exact fun i hi j hj eq => inj i hi j hj (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem reconstruct (a : i/d = j/d) (b : i%d = j%d) : i = j := by
  calc
    i = i/d*d+i%d := (Archive.iadd ..).symm
    _ = j/d*d+j%d := by rw [a,b]
    _ = j := Archive.iadd ..

theorem quotient (S : Finset ℕ) (h : 0 < d) :
    S.card ≤ (S.image (·/d)).card*d :=
  by_digit S (·/d) (·%d) d (fun _ _ => Nat.mod_lt _ h)
    (fun _ _ _ _ => reconstruct)

end GMP.Near.Partition
