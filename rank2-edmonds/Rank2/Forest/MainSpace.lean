import Rank2.Forest.Stockpile

/-!
# Projected corrections for the three tables
The invariant stores the exact difference of the dense projected
core from its epoch value. Only shifted right factors times the old
projection and the changed rows of the projection itself are added.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Space Charge
open scoped Classical

variable {m p : ℕ} {K I J L : Type} [Field K] [Fintype I] [Fintype J]
    {O Y Z : Memory m p} {H : Tracks O Y}
    {C C₀ D : Mid m K} {R R₀ W : EntryTable m p K} {u : Probe p K}
    {b d : Right m K} {F G : Matrix L (Line m) K}
    {A : Mid m K} {U : Matrix I (Line m) K} {V : Matrix J (Line m) K}
    {S : Finset Y.nodes} {f : Y.nodes → Z.nodes}

structure MainSpace (H : Tracks O Y) (A C : Mid m K) (b : Right m K)
    (F : Matrix L (Line m) K) (U : Matrix I (Line m) K) : Prop where
  first : Spans U (F*Y.forest.Q C b)
  core : Spans U (C*Y.forest.Q C b - A)
  stock : Stockpile H A U

namespace MainSpace

theorem init (hf : F*O.forest.Q C b = 0) (U : Matrix I (Line m) K) :
    MainSpace (Tracks.beginAt O) (C*O.forest.Q C b) C b F U :=
  ⟨by rw [hf]; exact .zero _,by rw [sub_self]; exact .zero _,Stockpile.init ..⟩

theorem extend (h : MainSpace H A C b F U)
    (hb : Bond f S C D b d) (hL : Tracks.Holds f)
    (hu : Spans V U)
    (ho : Y.Canonical b) (hn : Z.Canonical d)
    (hy : Y.forest.Valid C b R) (hz : Z.forest.Valid D d W)
    (hl : Spans V ((G-F)*Y.forest.Q C b))
    (hm : Spans V ((D-C)*Y.forest.Q C b))
    (hnew : ∀ i, Y.forest.active i = false → Z.forest.active i = true → ∀ j,
      Spans V (atRow A (i,j)) ∧ Spans V (covSpike (i,j) 1))
    (hd : ∀ i, rise Y Z i = true → ∀ j, Spans V (atRow A (i,j)))
    (hs : ∀ i ∈ H.extras S f Z.forest.set, Spans V (atRow A (O.forest.inPivot i)))
    (hk : ∀ i : Y.forest.Chosen, i.val ∈ touched f S →
      Spans V ((Y.forest.tree i).predicted C b))
    (ht : ∀ i : Z.forest.Chosen, i.val ∈ novel f S →
      Spans V ((Z.forest.tree i).predicted D d)) :
    MainSpace (H.nextAt S hb.carry hL) A D d G V := by
  have hq := hb.delta ho hn hy hz (fun i hi he j => (hnew i hi he j).2) hk ht
  refine ⟨?_,?_,h.stock.extend hb.carry hL hu (fun i hi he j => (hnew i hi he j).1) hd hs⟩
  · simpa only [sub_add_cancel] using (Space.projected hl hq).add (hu.trans h.first)
  · simpa only [sub_add_sub_cancel] using (Space.projected hm hq).add (hu.trans h.core)

theorem agrees {s : O.nodes → Finset O.nodes}
    (h : MainSpace H (C₀*O.forest.Q C₀ (R₀*u)) C b F U)
    (ha : H.Aligned (R₀*u) b) (ho : O.Original C₀ R₀ u)
    (hy : Y.forest.Valid C b R) (j : Y.forest.Chosen)
    (hp : ∀ i, (O.stamp i).locked = false →
      O.forest.Partners C₀ (R₀*u) (O.forest.inPivot i) i (s i))
    (hn : ∀ i, H.whereAt i = j.val → ∀ k ∈ s i, H.whereAt k = j.val) :
    Matches (Space.block (Y.forest.set j)) U (Y.forest.crossTable C b j) := by
  have contained (k) (hk : H.whereAt k = j.val) :
      Inside (O.forest.set k) (Y.forest.set j) := hk ▸ H.carry.move k
  by_cases hj : Stockpile.Contained H j.val
  · refine Space.residual_matches (hy.input j).1 (Or.inl ?_) h.core
    refine Space.stocked_matches ho.good.valid ?_
      (fun i hi => hp _ (H.surrounded j.property hi))
      (fun i _ => (ho.input i).2) ?_ (h.stock.stocked hj)
    · intro i v h₁ h₂
      exact contained _ (H.one h₂ h₁)
    · intro i hi k hk
      exact contained _ (hn i (H.of_inside hi) k hk)
  unfold Stockpile.Contained at hj
  push Not at hj
  obtain ⟨i,hi,he⟩ := hj
  have hset := (H.untouched i he).trans (congrArg Y.forest.set hi)
  have hc := ha i he (hi ▸ j.property)
  have ht := hp i (H.surrounded j.property (contained _ hi))
  have hq := (hy.input j).1
  unfold Atlas.crossTable
  rw [←hset] at hq ⊢
  refine Space.stable_matches ho.good.valid ht (ho.input i).2 ?_ hc hq h.core
  intro k hk
  rw [hset]
  exact contained _ (hn i hi k hk)

end MainSpace
end Rank2.Forest
