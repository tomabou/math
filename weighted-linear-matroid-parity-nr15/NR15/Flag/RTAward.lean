import NR15.Flag.RTCharge

/-! Aggregate marks on a single containing path in the recorded forest.
Times are counted from a physical axis at the bottom of the path. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Skew NR15.Height NR15.Tier.Track Module
open Finset
open scoped Classical
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Wedge.Ext F (I → F)
variable {θ η : Option ℤ} {a b l w u d : ℤ}
  {p q s π ρ : I → ℤ} {X Y Z : List I}
variable [DecidableEq I] [Fintype I]
variable {x y z : Wedge.Ext F (I → F)} {A : Form F (I → F)} {L : Set I}
  {α β : Spin.Structure I} {H : Form F (I → F)}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {P : FamilyOut F I} {r : Bool}

variable {S : Finset ℤ} {i j k : I} {v : I → F} {h : v j = 1}

def age (κ : Archive F I) (i : I) (k : ℕ) :=
  ∑ j ∈ range k, if κ.zone j i then lengthAt κ j else 0

def award (κ : Archive F I) (S : Finset ℤ) (i : I) (X : List I) (k : ℕ) :=
  if ∀ t ∈ X, κ.zone k t then
    marks S (age κ i k) (beginAt κ k) (lengthAt κ k) else 0

def earnAt (κ : Archive F I) (S : Finset ℤ) (i : I) (X : List I) (m n : ℕ) :=
  ∑ k ∈ Ico m n, award κ S i X k

theorem unchanged (κ : Archive F I) (S : Finset ℤ) (i : I)
    (k : κ.Known n α.zone π p s l j v B) (a : i ∈ X) (m : ℕ)
    (b : m ≤ n) (h : Pick α X) :
    age κ i (n+1) = age κ i n + l ∧
    earnAt κ S i X m (n+1) = earnAt κ S i X m n + marks S (age κ i n) (p j) l := by
  have f (t) (g : t ∈ X) : κ.zone n t := (k.area t).mpr (h.belongs _ g)
  have d : lengthAt κ n = l := k.time
  have e : beginAt κ n = p j := k.base
  constructor
  · rw [age,age,sum_range_succ,ite_eq_left (f i a),d]
  rw [earnAt,earnAt,←sum_Ico_consecutive _ b (Nat.le_succ _),Nat.Ico_succ_singleton,
    sum_singleton,award,ite_eq_left f,e,d]

theorem apart_marks (h : Kept κ.Known r m α π p s P B)
    (e : k ∈ X) (d : k ∉ α.zone) (S : Finset ℤ) (i : I) :
    earnAt κ S i X m (m+α.nodes) = 0 := by
  refine sum_eq_zero (fun j b => ?_)
  obtain ⟨a,u⟩ := mem_Ico.mp b
  rw [award,ite_eq_right (fun z => d (h.taped.span.inside j a u k (z k e)))]

theorem apart_age (h : Kept κ.Known r m α π p s P B)
    (d : i ∉ α.zone) : age κ i (m+α.nodes) = age κ i m := by
  rw [age,age,←sum_range_add_sum_Ico _ (Nat.le_add_right m α.nodes)]
  refine add_eq_left.mpr (sum_eq_zero (fun j b => ?_))
  obtain ⟨a,u⟩ := mem_Ico.mp b
  rw [ite_eq_right (fun z => d (h.taped.span.inside j a u i z))]

theorem apart_split (S : Finset ℤ) (i : I)
    (h : Kept κ.Known r m α π p s P B)
    {Q : FamilyOut F I} (t : Kept κ.Known r (m+α.nodes) β π p s Q E)
    (d : Disjoint α.zone β.zone) (x : Pick α X) (y : Pick β Y)
    (a : X ≠ []) (b : Y ≠ []) :
    earnAt κ S i (X++Y) m (m+(.merge α β : Spin.Structure I).nodes) = 0 := by
  obtain ⟨j,f⟩ := List.exists_mem_of_ne_nil _ a
  obtain ⟨k,g⟩ := List.exists_mem_of_ne_nil _ b
  have c := apart_marks (X:=X++Y) h (List.mem_append.mpr (.inr g))
    (fun u => Set.disjoint_left.mp d u (y.belongs _ g)) S i
  have v := apart_marks (X:=X++Y) t (List.mem_append.mpr (.inl f))
    (fun u => Set.disjoint_left.mp d (x.belongs _ f) u) S i
  unfold earnAt at *
  rw [Spin.Structure.nodes,← Nat.add_assoc,
    ← sum_Ico_consecutive _ (Nat.le_add_right m α.nodes) (Nat.le_add_right _ β.nodes),c,v,zero_add]

theorem Bound.reprice (h : Bound S a p d x) (u : ∀ i ∈ L, p i = q i) :
    Bound S a q d (push (mask F L) x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ g h => rw [map_add]; exact g.add h
  | scale c _ g => rw [map_smul]; exact g.scale c
  | term' X n e b =>
    rw [cut_word]
    split
    · rename_i r
      apply Bound.term' X n e
      unfold charge at *
      rwa [Rule.reweight X p q (fun i h => u i (r i h)),
        Rule.reweight X (adjust S a p) (adjust S a q) (fun i h => by
          unfold adjust
          rw [u i (r i h)])] at b
    exact .zero

end NR15.Flag.RT
