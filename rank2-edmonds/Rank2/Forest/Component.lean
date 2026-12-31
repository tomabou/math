import Mathlib.Data.Finset.Sort
import Rank2.Internal.Bundle
import Rank2.Internal.Contract
import Rank2.Forest.ColumnSets
import Rank2.Forest.Palette

/-!
# Connected subproblem
Changing the index set of the supported equation does not alter its
universal vanishing. Tracking the root and parent map gives exact equality
of the normalized predictions; no choice of projective unit is needed.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Component
open Internal Bundle Transfer Pencil Bridge Circuit.Palette

variable {m k : ℕ} {K : Type} [Field K] {B : Support m}
    {T : Tree B} {C : Mid m K} {b : Right m K}
    {σ : Fin k ↪ Fin m}

def points (B : Support m) : Fin (count B) ↪ Fin m :=
  ((Finset.univ.filter fun i => B i).orderEmbOfFin rfl).toEmbedding

theorem points_cover (B : Support m) : Covers (points B) B := by
  intro i
  change _ ↔ i ∈ Set.range ((Finset.univ.filter fun i => B i).orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  simp

def locate (h : Covers σ B) (i : Fin m) (hi : B i = true) := ((h i).mp hi).choose

@[simp] theorem locate_eq (h : Covers σ B) (i : Fin m) (hi : B i = true) :
    σ (locate h i hi) = i := ((h i).mp hi).choose_spec

theorem mem (h : Covers σ B) (i : Fin k) : B (σ i) = true := (h _).mpr ⟨i,rfl⟩

def subTree (T : Tree B) (h : Covers σ B) : Tree (Support.all k) where
  root := locate h T.root T.mem
  parent := fun i => locate h (T.parent (σ i)) (T.stays _ (mem h i))
  depth := T.depth ∘ σ
  mem := rfl
  rooted := σ.injective (by simp [T.rooted])
  base := by simp [T.base]
  stays := fun _ _ => rfl
  up := by
    intro i _ hi
    have hn : σ i ≠ T.root := fun he => hi (σ.injective (by simpa using he))
    simpa using T.up (σ i) (mem h i) hn

section
variable (T) (h : Covers σ B) (C b)
@[simp] theorem parent (i : Fin k) :
    σ ((subTree T h).parent i) = T.parent (σ i) := locate_eq h _ (T.stays _ (mem h i))

@[simp] theorem root : σ (subTree T h).root = T.root := locate_eq h _ T.mem

theorem ne_root (i : Fin k) : i ≠ (subTree T h).root ↔ σ i ≠ T.root :=
  not_congr (σ.injective.eq_iff.symm.trans (by rw [root]))

theorem oriented (i j : Fin k) :
    orient (subB σ C) (subR σ b) i j = orient C b (σ i) (σ j) := rfl

theorem product (n : ℕ) (i : Fin k) :
    (subTree T h).product (subB σ C) (subR σ b) n i = T.product C b n (σ i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Tree.product,Tree.product,ih,Tree.ratio,Tree.ratio,oriented,oriented,parent]

theorem weight (i : Fin k) :
    (subTree T h).weight (subB σ C) (subR σ b) i = T.weight C b (σ i) :=
  product _ _ _ _ _ _

theorem predicted :
    subL σ (T.predicted C b) = (subTree T h).predicted (subB σ C) (subR σ b) := by
  ext u q
  simp only [Tree.predicted,Matrix.of_apply,subL,Matrix.submatrix_apply,atLine,
    id_eq,Support.all,ite_true,mem h,weight]
  rfl

theorem safe : Safe (subTree T h) (subB σ C) (subR σ b) ↔ Safe T C b := by
  constructor
  · intro hs
    constructor
    · intro i hi
      obtain ⟨j,rfl⟩ := (h _).mp hi
      exact hs.live j rfl
    · intro i hi hn
      obtain ⟨j,rfl⟩ := (h _).mp hi
      simpa only [oriented,parent] using hs.edges j rfl ((ne_root T h j).mpr hn)
  · intro hs
    constructor
    · exact fun i _ => hs.live _ (mem h i)
    · intro i _ hi
      rw [oriented,oriented,parent]
      exact hs.edges _ (mem h i) ((ne_root T h i).mp hi)

theorem bad : Bad (subTree T h) (subB σ C) (subR σ b) ↔ Bad T C b := by
  rw [Bad,←predicted,h.local_iff,Bad]

theorem moveC (S : Mid k K) :
    subB σ (advance C (insert σ S)) = advance (subB σ C) S := by
  rw [advance,inserted_product,advance]
  change _ = _ + _ * _ * _
  rw [←pick_sub σ (C + _),←pick_sub σ C,Matrix.mul_add,Matrix.add_mul,
    ← mul_pick,← pick_mul]
  simp only [Matrix.mul_assoc]

theorem moveb (S : Mid k K) :
    subR σ (moveR C (insert σ S) b) = moveR (subB σ C) S (subR σ b) := by
  rw [moveR,inserted_product,moveR,←pick_sub,←mul_pick,←pick_mul]
  have sub (d : Right m K) : subR σ d = (pick σ).transpose * d := (pick_mul _ _).symm
  rw [sub,sub,Matrix.mul_add]
  simp only [Matrix.mul_assoc]

theorem answer {u : Fin k → K}
    (ha : Answer (subTree T h) (subB σ C) (subR σ b) u) :
    Answer T C b (Bundle.extend σ u) := by
  obtain ⟨_,S,hS,hw,he⟩ := ha
  refine ⟨h.on _,_,insert_resolves _ _ hS,?_,?_⟩
  · rw [← safe T _ _ h,moveC,moveb]; exact hw
  · rw [← bad T _ _ h,moveC,moveb]; exact he

theorem vanished {t : Fin m → K}
    (hv : Vanishes ((subTree T h).predicted (subB σ C) (subR σ b))
      (subB σ C) (subR σ b) (Support.all k) 0) :
    Vanishes (T.predicted C b) C b B t := by
  rw [←predicted] at hv
  have : Nonempty (Fin k) := ⟨(subTree T h).root⟩
  apply vanishes_of_test
  intro L _ f x hx S hs
  obtain ⟨u,rfl⟩ := h.exists hx
  have he := of_regular ((regular_iff _ _ _).mp hs.regular)
  have hz := hv.test f u (by simp [Support.all]) he
  rw [←pick_sub] at he
  rw [← hs.res_eq,scale_extend,restrict_transfer _ he,pick_sub,mul_pick,pick_mul]
  exact hz

end
end Rank2.Forest.Component
