import NR15.Tier.FbNest
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Bonds
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset ((Fin n ⊕ Fin n))} {M : Finset ((Fin n ⊕ Fin n))}
  {i j : Fin k} {S T : Finset ((Fin n ⊕ Fin n))} {x y : Option (Fin k)}

/-- The accounting tree has a fresh point for each selected endpoint and a
separate supply of unused rows. Both exist solely in the proof. -/
abbrev Space (n k : ℕ) := (Fin n ⊕ Fin n) ⊕ Fin k ⊕ Fin k

def pad (k : ℕ) (M : Finset ((Fin n ⊕ Fin n))) : Finset (Space n k) :=
  M.disjSum ((∅ : Finset (Fin k)).disjSum univ)

def lift (B : Fin k → Finset ((Fin n ⊕ Fin n))) (i : Fin k) (S : Finset ((Fin n ⊕ Fin n))) :
    Finset (Space n k) :=
  S.disjSum ((univ.filter fun t => t ≤ i ∧ B t ⊆ S).disjSum ∅)

def box (B Y : Fin k → Finset ((Fin n ⊕ Fin n))) : Option (Fin k) → Finset (Space n k)
  | none => univ
  | some i => lift B i (Y i)

structure Lined (B : Fin k → Finset ((Fin n ⊕ Fin n))) : Prop where
  live : ∀ i, (B i).Nonempty
  overlap : ∀ i j, i < j → ¬ Disjoint (B i) (B j) → B i ⊆ B j

structure Halves (B Y : Fin k → Finset ((Fin n ⊕ Fin n))) (M : Finset ((Fin n ⊕ Fin n))) : Prop where
  child : ∀ i, Y i ⊆ B i
  layer : ∀ i j, i < j → B i ⊆ B j → B i ⊆ Y j ∨
    (Disjoint (B i) (Y j) ∧ (B i ∩ M).card * 2 ≤ (B j ∩ M).card)

@[simp] theorem mem_left {a : (Fin n ⊕ Fin n)} :
    Sum.inl a ∈ lift B i S ↔ a ∈ S := by simp [lift]

@[simp] theorem mem_tip {t : Fin k} :
    Sum.inr (Sum.inl t) ∈ lift B i S ↔ t ≤ i ∧ B t ⊆ S := by simp [lift]

theorem up (h : i ≤ j) (d : S ⊆ T) : lift B i S ⊆ lift B j T := by
  apply disjSum_mono d
  apply disjSum_mono _ (Subset.refl _)
  exact monotone_filter_right _ fun _ _ e => ⟨e.1.trans h,e.2.trans d⟩

theorem step (h : lift B i (B i) ⊆ lift B j T) : i ≤ j ∧ B i ⊆ T :=
  mem_tip.mp (h (mem_tip.mpr ⟨le_rfl,Subset.refl _⟩))

theorem apart (l : Lined B) (d : Disjoint S T) :
    Disjoint (lift B i S) (lift B j T) := by
  refine disjoint_left.mpr ?_
  rintro (a | (b | c)) u v
  · exact disjoint_left.mp d (mem_left.mp u) (mem_left.mp v)
  · obtain ⟨z,h⟩ := l.live b
    exact disjoint_left.mp d ((mem_tip.mp u).2 h) ((mem_tip.mp v).2 h)
  · simp [lift] at u

theorem below : lift B i S ⊂ univ := by
  refine ⟨subset_univ _,fun e => ?_⟩
  have d := e (mem_univ (Sum.inr (Sum.inr i)))
  simp [lift] at d

theorem strictly (d : i < j) (e : B i ⊆ B j) : lift B i (B i) ⊂ lift B j (B j) :=
  ⟨up d.le e,fun u => d.not_ge (step u).1⟩

theorem counted : (lift B i S ∩ pad k M).card = (S ∩ M).card := by
  have h : lift B i S ∩ pad k M = (S ∩ M).disjSum ∅ := by
    ext a
    rcases a with a|b|c <;> simp [lift,pad]
  simp [h]

theorem tree (l : Lined B) : Tree (box B B) := by
  refine ⟨?_,?_,none,rfl⟩
  · rintro (_|i) (_|j) h
    · rfl
    · exact False.elim ((below (B:=B) (i:=j) (S:=B j)).2 h.subset)
    · exact False.elim ((below (B:=B) (i:=i) (S:=B i)).2 h.symm.subset)
    · exact congrArg some (le_antisymm (step h.subset).1 (step h.symm.subset).1)
  · rintro (_|i) (_|j) a u v
    · exact Or.inl (Subset.refl _)
    · exact Or.inr (subset_univ _)
    · exact Or.inl (subset_univ _)
    · rcases lt_trichotomy i j with e|rfl|e
      · exact Or.inl (up e.le (l.overlap _ _ e fun t => disjoint_left.mp (apart l t) u v))
      · exact Or.inl (Subset.refl _)
      · exact Or.inr (up e.le (l.overlap _ _ e fun t => disjoint_left.mp (apart l t) v u))

theorem cuts (l : Lined B) (h : Halves B Y M) :
    Cuts (box B B) (box B Y) (pad k M) := by
  refine ⟨tree l,?_,?_⟩
  · rintro (_|i)
    · exact Subset.refl _
    · exact up le_rfl (h.child i)
  · rintro (_|j) (_|i) p
    · exact Or.inl (Subset.refl _)
    · exact Or.inl (subset_univ _)
    · exact False.elim (p.2 (subset_univ _))
    · obtain ⟨u,v⟩ := step p.1
      have e : i < j := u.lt_of_ne (by rintro rfl;exact p.2 (Subset.refl _))
      rcases h.layer _ _ e v with f|⟨d,f⟩
      · exact Or.inl (up u f)
      · exact Or.inr ⟨apart l d,by simpa only [rows,box,counted] using f⟩

def region (l : Lined B) (h : Halves B Y M) (x : Option (Fin k)) : Region where
  I := Space n k
  H := Option (Fin k)
  M := pad k M
  S := box B B
  Y := box B Y
  x := x
  cuts := cuts l h
  small := by simp [mass,pad];omega

theorem size (l : Lined B) (h : Halves B Y M) :
    (region l h x).m = M.card + k + 1 := by simp [Region.m,region,pad,mass]

theorem width (l : Lined B) (h : Halves B Y M) :
    (region l h x).N = (n+n) + (k+k) + 1 := by
  change Fintype.card ((Fin n ⊕ Fin n) ⊕ Fin k ⊕ Fin k) + 1 = _
  simp only [Fintype.card_sum,Fintype.card_fin]

theorem alive [NeZero n] (_l : Lined B) : (box B B x).Nonempty := by
  cases x with
  | none => exact ⟨Sum.inl (Sum.inl 0),mem_univ _⟩
  | some i => exact ⟨Sum.inr (Sum.inl i),mem_tip.mpr ⟨le_rfl,Subset.refl _⟩⟩

end NR53.Recovery.Mid.Fir.Bonds


