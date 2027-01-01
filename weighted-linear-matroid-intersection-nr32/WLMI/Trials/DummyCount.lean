import WLMI.Distances.SketchPool
import WLMI.Random.Shared

/-! # A linear number of random dummy pairs valid over any field

Each group has twelve binary vectors. We include all 144 pairs within
each group. With high probability every nonzero row is nonzero on a
strict majority of the groups. This is simultaneous over all rows, even
for an infinite field, by recording at most r groups that span the failures.
-/
noncomputable section
namespace WLMI.Dummy
open Finset LV Function
variable {K : Type} [Field K] {r n m : ℕ}

abbrev Group (r : ℕ) := Bits r 12
abbrev Points (r : ℕ) := Fin (4*r) → Group r
abbrev Test (K : Type) (r : ℕ) := Fin r → K
abbrev Piece (r : ℕ) := Finset (Fin (4*r))

def vector (K : Type) [Field K] (x : Reduce.Mask r) : Test K r :=
  fun i => if x i then 1 else 0

def zero (u : Test K r) (b : Group r) : Prop := ∀ i, u ⬝ᵥ vector K (b i) = 0
def kernel (u : Test K r) (x : Points r) (s : Piece r) := ∀ i ∈ s, zero u (x i)

open Classical in
def missedBy (u : Test K r) (x : Points r) : Piece r := univ.filter fun i => zero u (x i)

@[simp] theorem mem_missed {u : Test K r} {x : Points r} {i} :
    i ∈ missedBy u x ↔ zero u (x i) := by classical simp [missedBy]

def Hits (K : Type) [Field K] (x : Points r) : Prop :=
  ∀ u : Test K r, u ≠ 0 → (missedBy u x).card < 2*r

theorem hit {x : Points r} (h : Hits K x) {u v : Test K r} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ i j k, u ⬝ᵥ vector K (x i j) ≠ 0 ∧ v ⬝ᵥ vector K (x i k) ≠ 0 := by
  classical
  have hs : (missedBy u x ∪ missedBy v x).card < (univ (α := Fin (4*r))).card := by
    rw [card_univ,Fintype.card_fin]
    apply lt_of_le_of_lt (card_union_le _ _)
    have := h _ hu; have := h _ hv; omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hs
  simp only [mem_union,mem_missed,not_or,zero,not_forall] at hi
  obtain ⟨⟨a,ha⟩,b,hb⟩ := hi
  exact ⟨i,a,b,ha,hb⟩

theorem rarely {u : Test K r} (hu : u ≠ 0) :
    2^12 * mass (zero u) ≤ Fintype.card (Group r) := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h; exact hu (funext h)
  have ha : 2*mass (fun b : Reduce.Mask r => u ⬝ᵥ vector K b = 0) ≤
      Fintype.card (Reduce.Mask r) := by
    simpa [dotProduct,vector,mul_ite] using Sketch.random_sum (j := id) injective_id hi
  exact missed _ ha 12

theorem spanned {v : Test K r} {ι : Type} (b : ι → Test K r)
    (h : ∀ i, v ⬝ᵥ b i = 0) {y : Test K r} (hy : y ∈ Submodule.span K (Set.range b)) :
    v ⬝ᵥ y = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact h i
  | zero => simp
  | add x y hx hy ix iy => rw [dotProduct_add,ix,iy,add_zero]
  | smul a x hx ix => simp [dotProduct_smul,ix]

theorem few (K : Type) [Field K] (x : Points r) (s : Piece r) :
    ∃ a : Piece r, a ⊆ s ∧ a.card ≤ r ∧
      ∀ u : Test K r, kernel u x a → kernel u x s := by
  classical
  let v : s × Fin 12 → Test K r := fun i => vector K (x i.1.val i.2)
  obtain ⟨κ,b,hb,he,hi⟩ := exists_linearIndependent' K v
  let _ := Fintype.ofInjective _ hb
  let f : κ → Fin (4*r) := fun i => (b i).1.val
  refine ⟨univ.image f,?_,?_,?_⟩
  · intro i h; obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact (b j).1.property
  · apply card_image_le.trans
    simpa [Test,Module.finrank_pi] using hi.fintype_card_le_finrank
  · intro u hu i h j
    refine spanned (v ∘ b) (fun t => hu (f t) (mem_image_of_mem f (mem_univ t)) (b t).2) ?_
    rw [he]; exact Submodule.subset_span ⟨(⟨i,h⟩,j),rfl⟩

def Deficit (K : Type) [Field K] (s : Piece r × Piece r) (x : Points r) :=
  r ≤ s.2.card ∧ Disjoint s.1 s.2 ∧
  (∃ u : Test K r, u ≠ 0 ∧ kernel u x s.1) ∧
  ∀ u : Test K r, kernel u x s.1 → kernel u x s.2

theorem deficit {x : Points r} (h : ¬ Hits K x) : ∃ s, Deficit K s x := by
  unfold Hits at h; push Not at h
  obtain ⟨u,hu,ht⟩ := h
  let t := missedBy u x
  obtain ⟨a,ha,hb,hc⟩ := few K x t
  refine ⟨(a,t \ a),?_,disjoint_sdiff_self_right,⟨u,hu,?_⟩,?_⟩
  · rw [card_sdiff_of_subset ha]
    change 2*r ≤ t.card at ht; omega
  · exact fun _ hi => mem_missed.mp (ha hi)
  · exact fun v hv i hi => hc v hv i (mem_sdiff.mp hi).1

end WLMI.Dummy
end

/-! # Uniform failure probability for the dummy extension -/
noncomputable section
namespace WLMI.Dummy
open Finset LV Function
variable {K : Type} [Field K] {r n m : ℕ}

def separate (s : Piece r) : Points r ≃
    ({i // i ∉ s} → Group r) × (s → Group r) :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => Group r)).trans
    (Equiv.prodComm _ _)

theorem outside {s : Piece r} (y : {i // i ∉ s} → Group r) (z : s → Group r)
    {i} (hi : i ∉ s) : (separate s).symm (y,z) i = y ⟨i,hi⟩ := by
  simp [separate,Equiv.piEquivPiSubtypeProd,hi]

theorem inside {s : Piece r} (y : {i // i ∉ s} → Group r) (z : s → Group r)
    (i : s) : (separate s).symm (y,z) i.val = z i := by
  simp [separate,Equiv.piEquivPiSubtypeProd,i.property]

theorem deficit_mass (K : Type) [Field K] (s : Piece r × Piece r) :
    2^(12*r)*mass (Deficit K s) ≤ Fintype.card (Points r) := by
  apply le_trans _ (Nat.one_mul _).le
  apply fiber_bound (separate s.2)
  intro y
  rw [one_mul]
  by_cases h : ∃ z, Deficit K s ((separate s.2).symm (y,z))
  · obtain ⟨z,hs,hd,⟨u,hu,he⟩,_⟩ := h
    have hm : mass (fun v => Deficit K s ((separate s.2).symm (y,v))) ≤
        mass (fun v : s.2 → Group r => ∀ i, zero u (v i)) := by
      apply mass_mono
      intro v hv i
      have ha : kernel u ((separate s.2).symm (y,v)) s.1 := by
        intro j hj
        have hb := he j hj
        have hn := disjoint_left.mp hd hj
        rw [outside y z hn] at hb
        rwa [outside y v hn]
      rw [← inside y v i]
      exact hv.2.2.2 u ha i.val i.property
    apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left 12 hs)) hm).trans
    rw [all_size,pow_mul,Fintype.card_coe,← mul_pow,Fintype.card_fun,Fintype.card_coe]
    exact Nat.pow_le_pow_left (rarely hu) _
  · push Not at h
    simp [mass,h]

theorem hits_mass (K : Type) [Field K] (hr : 0 < r) :
    16*mass (fun x : Points r => ¬ Hits K x) ≤ Fintype.card (Points r) := by
  have ht := mass_union_all (fun x : Points r => ¬ Hits K x)
    (Deficit K) (fun _ => deficit) (deficit_mass K)
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,← pow_add] at ht
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(4*r+4*r))
  apply le_trans _ ht
  rw [← mul_assoc,show (16:ℕ) = 2^4 by rfl,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end WLMI.Dummy
end
