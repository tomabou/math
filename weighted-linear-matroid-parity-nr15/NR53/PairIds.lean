import NR53.Reduction

/-! The two copies and connector pairs have distinct integer IDs.
The first p IDs are exactly the IDs of the input. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {r p : ℕ}

def number (r p : ℕ) : Orig r p ≃ Fin (p+p+r) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

theorem number_left (r : ℕ) (i : Fin p) :
    (number r p (.inl (.inl i))).val = i.val := rfl

theorem number_right (r : ℕ) (i : Fin p) :
    (number r p (.inl (.inr i))).val = p+i.val := rfl

theorem number_link (p : ℕ) (i : Fin r) :
    (number r p (.inr i)).val = p+p+i.val := rfl

namespace Choice

def encode (B : Choice r p) : Selection (p+p+r) :=
  B.keys.map (number r p).toEmbedding

@[simp] theorem encode_lt (B : Choice r p) (i : Orig r p) :
    number r p i ∈ B.encode ↔ i ∈ B.keys := by
  simp [encode]

@[simp] theorem encode_card (B : Choice r p) :
    B.encode.card = B.left.card+B.right.card+B.links.card := by
  simp [encode,keys]

def ofIds (T : Selection (p+p+r)) : Choice r p :=
  let U := T.map (number r p).symm.toEmbedding
  ⟨U.toLeft.toLeft,U.toLeft.toRight,U.toRight⟩

@[simp] theorem encode_ids (T : Selection (p+p+r)) : (ofIds T).encode = T := by
  unfold ofIds encode keys
  simp only [toLeft_disjSum_toRight]
  ext i
  simp

theorem left_mask (r p : ℕ) (a : Mem Bool) :
    (ofIds (univ.filter (fun i : Fin (p+p+r) => a i.val))).left =
    univ.filter (fun i : Fin p => a i.val) := by
  ext i
  let T := univ.filter (fun i : Fin (p+p+r) => a i.val)
  have e := encode_lt (ofIds T) (.inl (.inl i))
  rw [encode_ids] at e
  simp [keys] at e
  simpa only [T,mem_filter,mem_univ,true_and,number_left] using e.symm

theorem sum_encode (B : Choice r p) (f : Fin (p+p+r) → ℤ) :
    cost f B.encode = cost (f ∘ number r p) B.keys := by
  simp [encode,cost]

abbrev Axes (B : Choice r p) :=
  LocalAxes B.left B.links ⊕ LocalAxes B.right B.links

def keyLeg (B : Choice r p) : B.Axes → Orig r p × Bool
  | .inl (.inl (j,b)) => (.inl (.inl j.val),b)
  | .inl (.inr i) => (.inr i.val,false)
  | .inr (.inl (j,b)) => (.inl (.inr j.val),b)
  | .inr (.inr i) => (.inr i.val,true)

theorem leg_mem (B : Choice r p) (i : B.Axes) : (B.keyLeg i).1 ∈ B.keys := by
  rcases i with ((⟨j,b⟩|k)|(⟨j,b⟩|k)) <;> simp [keyLeg,keys]

def axis (B : Choice r p) (i : B.Axes) : ↥B.encode × Bool :=
  (⟨number r p (B.keyLeg i).1,(B.encode_lt _).mpr (B.leg_mem i)⟩,(B.keyLeg i).2)

theorem axis_bijective (B : Choice r p) : Function.Bijective B.axis := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j e
    have h : B.keyLeg i = B.keyLeg j :=
      Prod.ext ((number r p).injective (congrArg (fun x => x.1.val) e)) (congrArg (fun x : ↥B.encode × Bool => x.2) e)
    clear e
    rcases i with ((⟨i,a⟩|i)|(⟨i,a⟩|i)) <;>
      rcases j with ((⟨j,b⟩|j)|(⟨j,b⟩|j)) <;>
      simp [keyLeg] at h ⊢ <;> exact h
  · simp only [Axes,Fintype.card_sum ,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_bool,encode_card]
    omega

end Choice
end NR53
