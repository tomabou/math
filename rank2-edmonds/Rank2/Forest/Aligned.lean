import Rank2.Forest.Landed

/-!
# A common chart for nested trial displacements
Alignment is an equivalence relation. Every intermediate endpoint
therefore admits an estimate directly from the original input.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Bundle Palette Pencil Transfer

variable {m s h u v M : ℕ} {K J T : Type} [Field K] {g : Gauge K}
    {P Q R : Palette m J T K} {x y z : Fin m → K} {S : Mid m K}

def Aligned (P : Palette m J T K) (x : Fin m → K) (Q : Palette m J T K) (y : Fin m → K) :=
  ∃ S, Resolves P.C (scales (y-x)) S ∧ P.moved S = Q

theorem moved_zero (P : Palette m J T K) : P.moved 0 = P := by
  simp [moved,moveR,advance]

theorem Aligned.refl (P : Palette m J T K) (x : Fin m → K) : Aligned P x P x :=
  ⟨0,by rw [sub_self,show scales (0 : Fin m → K) = 0 by simp [scales]]; exact Transfer.zero _,
    moved_zero P⟩

theorem Aligned.trans (h : Aligned P x Q y) (k : Aligned Q y R z) : Aligned P x R z := by
  obtain ⟨S,hS,rfl⟩ := h
  obtain ⟨U,hU,rfl⟩ := k
  have hh := hS.compose hU
  rw [←scales_add,show y-x+(z-y) = z-x by abel] at hh
  exact ⟨_,hh,(P.moved_compose S U).symm⟩

theorem Aligned.unique (h : Aligned P x Q y) (k : Aligned P x R y) : Q = R := by
  obtain ⟨S,hS,rfl⟩ := h
  obtain ⟨U,hU,rfl⟩ := k
  rw [←hS.res_eq,hU.res_eq]

theorem Aligned.symm (h : Aligned P x Q y) : Aligned Q y P x := by
  obtain ⟨S,hS,rfl⟩ := h
  have ht : regular P.C (scales (y-x) + scales (x-y)) := by
    rw [←scales_add,show y-x+(x-y) = 0 by abel,show scales (0 : Fin m → K) = 0 by simp [scales]]
    exact (Transfer.zero _).regular
  have hh := of_regular (after_regular hS ht)
  have hu : Aligned P x (P.moved S) y := ⟨S,hS,rfl⟩
  exact ⟨_,hh,(hu.trans ⟨_,hh,rfl⟩).unique (.refl P x)⟩

theorem Aligned.restrict {σ : Fin s ↪ Fin m} (h : Aligned P x Q y)
    (he : ∀ i, i ∉ Set.range σ → x i = y i) :
    ∃ S : Mid s K, Resolves (subB σ P.C) (scales (y ∘ σ - x ∘ σ)) S ∧
      P.moved (Palette.insert σ S) = Q := by
  have hk : Bundle.extend σ (y ∘ σ - x ∘ σ) = y-x :=
    (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (patch_again he)))
  obtain ⟨U,hU,rfl⟩ := h
  have hr := hU.regular
  rw [←hk] at hr
  have hs := of_regular ((Bundle.regular_iff _ _ _).mp hr)
  have hh := insert_resolves _ _ hs
  rw [hk] at hh
  exact ⟨_,hs,by rw [←hh.res_eq,hU.res_eq]⟩

structure Ceiling (P : Palette m J T K) (x : Fin m → K) (g : Gauge K) (u h : ℕ) : Prop where
  bound : ∀ (Q : Palette m J T K) (y : Fin m → K), Aligned P x Q y →
      Stage.Bounded g u y → Measured Q y g h

theorem Ceiling.move (hc : Ceiling P x g u h) (he : Aligned P x Q y) :
    Ceiling Q y g u h := ⟨fun R z hr => hc.bound R z (he.trans hr)⟩

def deltaH (h u : ℕ) := u+h+3
def normH (M h u : ℕ) := 2 + multH M h (deltaH h u) + 3
def turnH (M h u : ℕ) := multH M (deltaH h u) (invH M (normH M h u))
def shiftH (M h u : ℕ) := h + multH M (multH M h (turnH M h u)) h + 3
def ceilingH (M h u : ℕ) := u + shiftH M h u

theorem aligned_size (hx : Stage.Bounded g h x) (hy : Stage.Bounded g u y)
    (hC : Small g h P.C) (hm : Fintype.card (Line m) ≤ M)
    (hs : Resolves P.C (scales (y-x)) S) : Small g (turnH M h u) S := by
  have hd : Small g (deltaH h u) (scales (y-x)) := by
    intro i j
    rw [scales,Matrix.diagonal_apply]
    split
    · exact height_sub (hy _) (hx _)
    · exact (height_zero g).trans (by unfold deltaH; omega)
  have hi : Small g 2 (1 : Mid m K) := by
    intro i j
    rw [Matrix.one_apply]
    split
    · exact height_one g
    · exact height_zero g
  have hv := hi.sub (hC.mul hd hm hm hm)
  have hu := hv.inverse hm ((Matrix.isUnit_iff_isUnit_det _).mp hs.regular).ne_zero
  rw [←hs.res_eq]
  exact hd.mul hu hm hm hm

theorem ceiling [Fintype J] (hp : Measured P x g h) (hm : Fintype.card (Line m) ≤ M)
    (hj : Fintype.card J ≤ M) (u : ℕ) : Ceiling P x g u (ceilingH M h u) := by
  constructor
  rintro Q y ⟨S,hS,rfl⟩ hy
  have hs := aligned_size hp.center hy hp.core hm hS
  have hf := hp.core.mul hs hm hm hm
  refine ⟨fun i => (hy i).trans (Nat.le_add_right ..),?_,?_⟩
  · have he := hf.mul hp.core hm hm hm
    exact fun i j => (height_add (hp.core i j) (he i j)).trans (Nat.le_add_left ..)
  · have he := hf.mul hp.right hm hm hj
    exact fun i j => (height_add (hp.right i j) (he i j)).trans (Nat.le_add_left ..)

end Rank2.Forest.Circuit
