import OI
import Mathlib.Data.Finset.Max
import Mathlib.Data.Sum.Order
import Mathlib.Order.PiLex
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Pi

/-!
# Tensor coordinates and homogeneous pivot transfer

We use the alphabet with a first constant slot followed by matrix entries
in lexicographic order. Lexicographic words have the same ordering after
an increasing relabeling of vertices. Zero-padded vectors preserve pivots.
Theorem `eq_of_pivots` identifies two nested subspaces when every
pivot of the larger subspace is also a pivot of the smaller one.
-/

set_option autoImplicit false
noncomputable section
namespace OI

variable {d h m n : ℕ}

abbrev KeySlot (d n : ℕ) :=
  Unit ⊕ₗ ((Fin n ×ₗ Fin d) ×ₗ (Fin n ×ₗ Fin d))

def slotKey : Slot d n → KeySlot d n
  | none => toLex (Sum.inl ())
  | some ((i,a),(j,b)) => toLex (Sum.inr (toLex (toLex (i,a),toLex (j,b))))

theorem slotKey_injective : Function.Injective (@slotKey d n) := by
  rintro (_ | ⟨⟨i,a⟩,⟨j,b⟩⟩) (_ | ⟨⟨k,c⟩,⟨l,e⟩⟩) <;> simp [slotKey]

theorem slot_move_lt (f : Fin m ↪o Fin n) (p q : Slot d m) :
    slotKey (move f p) < slotKey (move f q) ↔ slotKey p < slotKey q := by
  rcases p with _ | ⟨⟨i,a⟩,⟨j,b⟩⟩ <;> rcases q with _ | ⟨⟨k,c⟩,⟨l,e⟩⟩
  · simp [move,slotKey]
  · exact iff_of_true (Sum.Lex.sep _ _) (Sum.Lex.sep _ _)
  · exact iff_of_false (not_lt_of_gt (Sum.Lex.sep _ _)) (not_lt_of_gt (Sum.Lex.sep _ _))
  · simp [move,slotKey,Prod.Lex.toLex_lt_toLex,f.lt_iff_lt,
      f.injective.eq_iff]

theorem slot_move_injective (f : Fin m ↪o Fin n) :
    Function.Injective (@move d m n f) := by
  rintro (_ | ⟨⟨i,a⟩,⟨j,b⟩⟩) (_ | ⟨⟨k,c⟩,⟨l,e⟩⟩) <;> simp [move, f.injective.eq_iff]

def reword (f : Fin m ↪o Fin n) (p : Slots d h m) : Slots d h n :=
  fun t => move f (p t)

def wordKey (p : Slots d h n) : Lex (Fin h → KeySlot d n) :=
  toLex (fun t => slotKey (p t))

theorem wordKey_injective : Function.Injective (@wordKey d h n) := by
  intro x y e
  exact funext fun t => slotKey_injective (congrFun (toLex.injective e) t)

theorem reword_injective (f : Fin m ↪o Fin n) : Function.Injective (@reword d h m n f) := by
  intro x y e
  exact funext fun t => slot_move_injective f (congrFun e t)

theorem reword_lt (f : Fin m ↪o Fin n) (p q : Slots d h m) :
    wordKey (reword f p) < wordKey (reword f q) ↔ wordKey p < wordKey q := by
  change (∃ t, (∀ j, j < t → slotKey (move f (p j)) = slotKey (move f (q j))) ∧
      slotKey (move f (p t)) < slotKey (move f (q t))) ↔
    (∃ t, (∀ j, j < t → slotKey (p j) = slotKey (q j)) ∧ slotKey (p t) < slotKey (q t))
  simp only [slot_move_lt, slotKey_injective.eq_iff, (slot_move_injective f).eq_iff]

variable {F : Type*} [Field F]

/-- The position is the first nonzero entry of v. -/
def StartsAt (v : Slots d h n → F) (p : Slots d h n) : Prop :=
  v p ≠ 0 ∧ ∀ q, wordKey q < wordKey p → v q = 0

def HasPivot (W : Submodule F (Slots d h n → F)) (p : Slots d h n) : Prop :=
  ∃ v ∈ W, StartsAt v p

/-- The prescribed behavior of an embedding on coordinates in and out of its image. -/
def Padded (f : Fin m ↪o Fin n) (v : Slots d h m → F) (w : Slots d h n → F) : Prop :=
  (∀ p, w (reword f p) = v p) ∧
    (∀ q, q ∉ Set.range (reword f) → w q = 0)

theorem StartsAt.padded {v : Slots d h m → F} {p : Slots d h m}
    {f : Fin m ↪o Fin n} {w : Slots d h n → F}
    (hv : StartsAt v p) (hw : Padded f v w) : StartsAt w (reword f p) := by
  refine ⟨(hw.1 p).symm ▸ hv.1, ?_⟩
  intro q hq
  by_cases hq' : q ∈ Set.range (reword f)
  · obtain ⟨q,rfl⟩ := hq'
    rw [hw.1]
    exact hv.2 q ((reword_lt f q p).mp hq)
  · exact hw.2 q hq'

theorem HasPivot.padded {U : Submodule F (Slots d h m → F)}
    {V : Submodule F (Slots d h n → F)} {p : Slots d h m}
    (hp : HasPivot U p) (f : Fin m ↪o Fin n)
    (pad : ∀ v ∈ U, ∃ w ∈ V, Padded f v w) : HasPivot V (reword f p) := by
  obtain ⟨v,hv,hvp⟩ := hp
  obtain ⟨w,hw,hwv⟩ := pad v hv
  exact ⟨w,hw,hvp.padded hwv⟩

/-- Padding the spanning columns suffices to pad the entire span. -/
theorem pad_span {s : Set (Slots d h m → F)} {V : Submodule F (Slots d h n → F)}
    {f : Fin m ↪o Fin n} (pad : ∀ v ∈ s, ∃ w ∈ V, Padded f v w) :
    ∀ v ∈ Submodule.span F s, ∃ w ∈ V, Padded f v w := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact pad x hx
  | zero => exact ⟨0,V.zero_mem,fun _ => rfl,fun _ _ => rfl⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨u,hu,pu⟩ := ihx
    obtain ⟨w,hw,pw⟩ := ihy
    refine ⟨u+w, V.add_mem hu hw, ?_, ?_⟩
    · intro p
      simp only [Pi.add_apply, pu.1, pw.1]
    · intro p hp
      rw [Pi.add_apply, pu.2 p hp, pw.2 p hp, add_zero]
  | smul a x _ ih =>
    obtain ⟨u,hu,pu⟩ := ih
    refine ⟨a • u, V.smul_mem _ hu, ?_, ?_⟩
    · intro p
      rw [Pi.smul_apply, Pi.smul_apply, pu.1]
    · intro p hp
      rw [Pi.smul_apply, pu.2 p hp, smul_zero]

theorem exists_start {v : Slots d h n → F} (hv : v ≠ 0) :
    ∃ p, StartsAt v p := by
  classical
  let s := Finset.univ.filter (fun x => v x ≠ 0)
  have ne : s.Nonempty := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  obtain ⟨p,hp,least⟩ := Finset.exists_min_image s wordKey ne
  refine ⟨p,(Finset.mem_filter.mp hp).2, ?_⟩
  intro q hq
  by_contra h
  exact (not_le_of_gt hq) (least q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

/-- Equal pivot sets for nested subspaces imply equality, by canceling
the latest possible leading position of a vector outside the smaller space. -/
theorem eq_of_pivots {P W : Submodule F (Slots d h n → F)}
    (sub : P ≤ W) (has : ∀ p, HasPivot W p → HasPivot P p) : P = W := by
  classical
  apply le_antisymm sub
  by_contra bad
  rw [SetLike.le_def] at bad
  push_neg at bad
  obtain ⟨v,hv,out⟩ := bad
  let s := Finset.univ.filter fun p => ∃ w ∈ W, w ∉ P ∧ StartsAt w p
  have ne : s.Nonempty := by
    obtain ⟨p,hp⟩ := exists_start (v := v) (fun e => out (e.symm ▸ P.zero_mem))
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,out,hp⟩⟩
  obtain ⟨p,hp,latest⟩ := Finset.exists_max_image s wordKey ne
  obtain ⟨w,hw,hout,hw₀⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨u,hu,hu₀⟩ := has p ⟨w,hw,hw₀⟩
  let c := w p / u p
  let z := w - c • u
  have hz : z ∈ W := W.sub_mem hw (W.smul_mem _ (sub hu))
  have nz : z ∉ P := by
    intro belongs
    have back := P.add_mem belongs (P.smul_mem c hu)
    exact hout (by simpa only [z,sub_add_cancel] using back)
  obtain ⟨q,hq⟩ := exists_start (v := z) (fun e => nz (e.symm ▸ P.zero_mem))
  have before := latest q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,nz,hq⟩)
  apply hq.1
  rcases before.eq_or_lt with e | lt
  · obtain rfl := wordKey_injective e
    simp only [z,c,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hu₀.1,sub_self]
  · simp only [z,Pi.sub_apply,Pi.smul_apply,hw₀.2 q lt,hu₀.2 q lt,smul_zero,sub_self]

end OI
