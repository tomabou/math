module

public import Delta.BaseProduct

/-! Pointwise products over the transform ring use recursive polynomial
matrix products over F, followed by a single fold of each entry. -/
@[expose] public section

namespace Delta
namespace Fourier
open Matrix Polynomial View
noncomputable section

variable {F W : Type*} [Field F] {I J K : Type} {Γ : View W F}
    {b c t ρ m a n : ℕ} {r : Rate}

theorem Table.collect {A : W → Matrix I J (RingAt F ρ m)} (h : Table Γ A) :
    ∃ M : W → Matrix I J F[X], Γ.HasP M ∧
      ∀ w, Γ.live w → Short (M w) (m*ρ) ∧ (M w).map (project F ρ m) = A w := by
  choose p hp bp using h
  refine ⟨fun w => Matrix.of fun i j => p i j w,fun i j k => hp i j k,fun w hw =>
    ⟨fun i j => (bp i j w hw).1,?_⟩⟩
  exact Matrix.ext fun i j => (bp i j w hw).2

theorem table_fold [Fintype I] [Fintype K] {A : W → Matrix I K F[X]} (hr : Radix ρ) (hm : 0 < m)
    (ha : Γ.HasP A) (ba : ∀ w, Γ.live w → Short (A w) (m*ρ+m*ρ)) :
    Plan r Γ (Fintype.card I * Fintype.card K * (m*ρ)) fun Δ =>
      Table Δ (fun w => (A w).map (project F ρ m)) := by
  let x := fun (ij : I × K) (w : W) => project F ρ m (A w ij.1 ij.2)
  have v := Plan.uniform (P := fun ij Δ => Rep Δ (x ij))
    (fun _ _ _ d h => h.mono d) fun ij =>
      fold_build (r := r) (p := fun w => A w ij.1 ij.2) hr hm
        (ha _ _) (fun w hw => ba w hw _ _)
  rw [Fintype.card_prod,Nat.mul_one] at v
  exact v.post fun _ _ h i j => h (i,j)

theorem point [Fintype I] [Fintype J] [Fintype K] (hr : Radix ρ) (hm : 0 < m)
    (ih : MulAt W F r b (m*ρ) c)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ b) (hk : Fintype.card K ≤ b)
    {A : W → Matrix I J (RingAt F ρ m)} {B : W → Matrix J K (RingAt F ρ m)}
    (ha : Table Γ A) (hb : Table Γ B) :
    Plan r Γ (c+b*b*(m*ρ)) fun Δ => Table Δ (fun w => A w * B w) := by
  obtain ⟨U,hu,bu⟩ := ha.collect
  obtain ⟨V,hv,bv⟩ := hb.collect
  refine (ih hi hj hk hu hv (fun w hw => (bu w hw).1) (fun w hw => (bv w hw).1)).bind ?_
  intro Δ d h
  have bound (w) (hw : Δ.live w) := (bu w (d.1 w hw)).1.mul (bv w (d.1 w hw)).1
    (Nat.mul_pos hm hr.pos)
  refine ((table_fold hr hm h bound).weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul hi hk))).post ?_
  intro Λ e z i j
  refine (z i j).congr ?_
  intro w hw
  have hh := (d.trans e).1 w hw
  change ((U w * V w).map (project F ρ m)) i j = (A w * B w) i j
  rw [Matrix.map_mul,(bu w hh).2,(bv w hh).2]

def inRing (ρ m : ℕ) (A : Fin n → Matrix I K F[X]) (l : Fin n) :=
  (A l).map (project F ρ m)

theorem in_table {A : W → Matrix I J F[X]} (ha : Γ.HasP A) (hd : 0 < a)
    (hl : a ≤ m*ρ) (l : Fin n) :
    Table Γ (fun w => inRing ρ m (blocks n a (A w)) l) := by
  intro i j
  refine ⟨fun w => blocks n a (A w) l i j, ?_,
    fun w _ => ⟨(blocks_short n hd (A w) l i j).trans_le hl, rfl⟩⟩
  intro k
  by_cases hk : k < a
  · exact (ha i j (k+l.val*a)).congr fun _ _ => (part_low _ _ hk).symm
  · exact Γ.zero.congr fun _ _ => (part_high _ _ (le_of_not_gt hk)).symm

theorem fourier_conv [Fintype J] (hn : a+a ≤ n)
    {A : Matrix I J F[X]} {B : Matrix J K F[X]} (ha : Short A (a*a)) (hb : Short B (a*a))
    (ρ m k : ℕ) :
    transform (y F ρ m) (inRing ρ m (conv (blocks n a A) (blocks n a B))) k =
      transform (y F ρ m) (inRing ρ m (blocks n a A)) k *
      transform (y F ρ m) (inRing ρ m (blocks n a B)) k := by
  unfold inRing
  rw [transform_map,transform_map,transform_map,evaluate_conv _ _ _ _ (no_wrap hn ha hb)]

theorem forward [Fintype I] [Fintype J] {A : W → Matrix I J F[X]}
    (hr : Radix ρ) (hm : 0 < m) (ht : ρ^t = m*ρ) (hd : 0 < a) (hl : a ≤ m*ρ)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ b) (ha : Γ.HasP A) :
    Plan r Γ (b*b*fftCost ρ m t) fun Δ => ∀ k,
      Table Δ (fun w => transform (y F ρ m) (inRing ρ m (blocks (ρ^t) a (A w))) k) :=
  (fft_matrix hr hm ht _ (in_table ha hd hl)).weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul hi hj))

def stages (b c ρ m t : ℕ) := b*b*fftCost ρ m t + b*b*fftCost ρ m t +
  (ρ^t*(c+b*b*(m*ρ)) + b*b*fftCost ρ m t)

theorem inverse_stage [Fintype I] [Fintype J] [Fintype K]
    (hr : Radix ρ) (hm : 0 < m) (ht : ρ^t = m*ρ) (hd : 0 < a) (hl : a+a ≤ ρ^t)
    (ih : MulAt W F r b (ρ^t) c)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ b) (hk : Fintype.card K ≤ b)
    {A : W → Matrix I J F[X]} {B : W → Matrix J K F[X]}
    (ha : Γ.HasP A) (hb : Γ.HasP B)
    (ba : ∀ w, Γ.live w → Short (A w) (a*a)) (bb : ∀ w, Γ.live w → Short (B w) (a*a)) :
    Plan r Γ (stages b c ρ m t) fun Δ => ∀ l : Fin (ρ^t),
      Table Δ (fun w => (conv (blocks (ρ^t) a (A w)) (blocks (ρ^t) a (B w)) l).map
        (fun p => project F ρ m ((↑(ρ^t : ℕ)) * p))) := by
  have h₁ := forward (r := r) hr hm ht hd (by omega) hi hj ha
  have h₂ := forward (r := r) hr hm ht hd (by omega) hj hk hb
  let U := fun w => blocks (ρ^t) a (A w)
  let V := fun w => blocks (ρ^t) a (B w)
  let C := fun w => inRing ρ m (conv (U w) (V w))
  let Z := fun w => fun l : Fin (ρ^t) => transform (y F ρ m) (C w) l.val
  refine (h₁.both h₂ (fun _ _ d h i => (h i).mono d) (fun _ _ d h i => (h i).mono d)).bind ?_
  rintro Δ d ⟨p,q⟩
  rw [ht] at ih
  have hz (l : Fin (ρ^t)) : Plan r Δ (c+b*b*(m*ρ)) fun Λ =>
      Table Λ (fun w => Z w l) := by
    refine (point hr hm ih hi hj hk (p l.val) (q l.val)).post ?_
    intro Λ e hh i j
    refine (hh i j).congr ?_
    intro w hw
    have hw' := (d.trans e).1 w hw
    exact congrArg (fun M => M i j)
      (fourier_conv hl (ba w hw') (bb w hw') ρ m l.val).symm
  have v := Plan.uniform (P := fun l Λ => Table Λ (fun w => Z w l))
    (fun _ _ _ e h => h.mono e) hz
  rw [Fintype.card_fin] at v
  refine v.bind ?_
  intro Λ e h
  refine ((fft_matrix hr hm ht Z h).weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul hi hk))).post ?_
  intro Θ _ g l i j
  refine (g (ρ^t-l.val) i j).congr ?_
  intro w _
  have he := inverse (root F hr ht) (fun x => C w x i j) l
  simpa only [transform,of_apply,map_apply,Z,C,U,V,inRing,map_mul,map_natCast] using he

end
end Fourier
end Delta
