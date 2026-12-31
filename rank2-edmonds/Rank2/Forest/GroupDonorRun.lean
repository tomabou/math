import Rank2.Forest.GroupDonors

/-! Joint charge for the two size histograms, majority scatter and
reading back the winning directory numbers. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Donation
open GroupWrite

variable {m p : ℕ} {Y Z : Memory m p} {K : Type} {A : Wire}
    [Field K] [DecidableEq K] {f : Y.nodes → Z.nodes}

theorem test_ok (g : Gauge K) (x : A K) (f : Y.nodes → Z.nodes) (i : Y.nodes) :
    Meets ((test (A:=A) f i).run (height g) (x,size Y,size Z))
      (decide (eligible f i)) 24 0 := by
  have he : (size Z (f i) + 1 ≤ size Y i + size Y i) ↔ eligible f i := by
    unfold size eligible
    omega
  have hb : decide (size Z (f i) + 1 ≤ size Y i + size Y i) = decide (eligible f i) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using he)
  exact ⟨hb,(by decide : 10 ≤ 24),le_rfl⟩

theorem seek_ok (g : Gauge K) (x : A K) (hc : Charge.Carries Y.forest Z.forest f) :
    Selects g (seek f) x (fun s => s = expected f) (70*m*levels m) 0 := by
  have hh := pair_meets (sizes_ok g x Y) (sizes_ok g x Z)
  have hi : Fintype.card Y.nodes ≤ m := Y.cover.bound.trans (Charge.count_le _)
  have hj : Fintype.card Z.nodes ≤ m := Z.cover.bound.trans (Charge.count_le _)
  have hs := GroupWrite.selected (g:=g) (x:=(x,size Y,size Z)) (A:=Both A (Sizes Y Z))
    (owner:=f) (ok:=eligible f) (r:=fun i => .addr (f i)) (q:=test f)
    hi hj (fun _ => ⟨rfl,(by decide : 1 ≤ 12),le_rfl⟩) (test_ok g x f)
  refine (Arrives.keep hh (Arrives.bind (v:=0) (b:=0) hs ?_)).weaken ?_ le_rfl
  · rintro d _ ⟨hd,rfl⟩
    exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨packaged hc hd,rfl⟩
  have h : m ≤ m * levels m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  ring_nf at h ⊢
  omega

theorem call {J : Type*} {W : J → Wire} {P : ∀ j, W j K → Prop}
    {k : Selection f → Flow A W} {w h : ℕ} {g : Gauge K} {x : A K}
    (hc : Charge.Carries Y.forest Z.forest f)
    (hk : Arrives g (k (expected f)) x P w h) :
    Arrives g ((seek f).bind k) x P (70*m*levels m+w) h := by
  refine (Arrives.bind (v:=w) (b:=h) (seek_ok g x hc) ?_).weaken le_rfl (max_le (Nat.zero_le _) le_rfl)
  rintro _ _ ⟨rfl,rfl⟩
  exact hk

end Donation
end Rank2.Forest
