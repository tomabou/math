import Rank2.Large.RestoreRank

/-! Recompute the current small resolvent and the selected pivot
directly from the accumulated point and immutable matrices. Thus
their height bounds are independent of the number of updates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Run Code Scheme Transfer Pencil

abbrev Original (m : ℕ) (I J : Type) :=
  Both (Mat I (Line m)) (Both (Mat (Line m) (Line m)) (Mat (Line m) J))

def Instance.data {m : ℕ} {I J K : Type} (D : Instance m I J K) : Original m I J K :=
  (D.L,D.C,D.R)

namespace Site
variable {m n b w H G : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {α : Site m I J} {W : Finset (Fin m)}
  {M : Matrix I I K} {N : Matrix J J K} {D : Instance m I J K}
  {x : Fin m → K} {g : Gauge K}

def diagonal (W : Finset (Line m)) : Code (Point m) (Mat W W) :=
  matrix fun i j => if i = j then .atIdx .arg i.val.1 else .lit false

theorem diagonal_ok (k : Scheme n w H G) (hx : Stage.Bounded g b x)
    (hb : 2 ≤ b) {S : Finset (Line m)} (hs : Fintype.card S ≤ n) :
    k.Done g b x (diagonal S) (sectionM (scales x) S) 1 := by
  have hv : b ≤ roof n H G b 1 := roof_mono n H G b (Nat.zero_le 1)
  have hh (i j : S) :
      Forest.Gives g (if i = j then Code.atIdx Code.arg i.val.1 else .lit false)
        (A := Point m) x (scales x i.val j.val) 2 b := by
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte,scales,Matrix.diagonal_apply_eq]
      exact ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hx _⟩
    · simp only [h,↓reduceIte,scales,Matrix.diagonal_apply_ne _ (mt Subtype.ext h)]
      exact (Forest.Gives.zero _ _).weaken (by decide) hb
  rw [section_eq]
  exact ⟨(matrix_meets (f := fun i j : S => if i = j then Code.atIdx Code.arg i.val.1 else .lit false)
    (M := (scales x).submatrix ((↑) : S → Line m) (↑))
    (x := x) (fun i j => (hh i j).meets)).weaken
      (by rw [one_mul]; exact (Code.area k.pos hs hs (by decide)).trans k.area) hv,
    fun i j => (hh i j).small.trans hv⟩

abbrev Context (m : ℕ) (I J : Type) := Both (Original m I J) (Point m)

def current (k : Scheme n w H G) (α : Site m I J) :
    Code (Context m I J) α.Frame :=
  let l : Code (Context m I J) _ := Code.seq .fst .fst
  let c : Code (Context m I J) _ := Code.seq .fst (.seq .snd .fst)
  let r : Code (Context m I J) _ := Code.seq .fst (.seq .snd .snd)
  let y := k.resolvent (Scheme.cut α.W α.W c) (.seq .snd (diagonal α.W))
  .pair l (.pair c (.pair r (.pair y (k.localPivot α.Y α.Z α.W l r y))))

set_option maxHeartbeats 600000 in
theorem current_ok (k : Scheme n w H G) (hd : D.Small g b) (hx : Stage.Bounded g b x)
    (hb : 2 ≤ b) (hs : α.W = coords W) (hw : Within W x) (hr : regular D.C (scales x))
    (hm : Chart M α.Y (space D.L α.W)) (hn : Chart N α.Z (space D.Rᵀ α.W))
    (hc : α.W.card ≤ n) :
    ∃ Q, Window D α W x M N Q ∧ (D.atSite α N x Q).Ready g (roof n H G b 13) n ∧
    Meets ((current k α).run (height g) (D.data,x)) (D.atSite α N x Q).frame
      (21*w) (roof n H G b 13) := by
  let u : Context m I J K := (D.data,x)
  have h₁ : k.Done g b u (.seq .fst .fst) D.L 0 := Done.start _ ⟨rfl,le_rfl,le_rfl⟩ hd.1
  have h₂ : k.Done g b u (.seq .fst (.seq .snd .fst)) D.C 0 :=
    Done.start _ ⟨rfl,le_rfl,le_rfl⟩ hd.2.1
  have h₃ : k.Done g b u (.seq .fst (.seq .snd .snd)) D.R 0 :=
    Done.start _ ⟨rfl,le_rfl,le_rfl⟩ hd.2.2
  have ht : Fintype.card α.W ≤ n := (Fintype.card_coe _).le.trans hc
  have hy : Fintype.card α.Y ≤ n := by
    rw [Fintype.card_coe,← hm.dim]; exact ((cols D.L).size _).trans hc
  have hz : Fintype.card α.Z ≤ n := by
    rw [Fintype.card_coe,← hn.dim]; exact ((cols D.Rᵀ).size _).trans hc
  have h₄ : Meets ((Code.snd : Code (Context m I J) _).run (height g) u) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₅ := diagonal_ok k hx hb ht
  have h₆ : k.Done g b u (.seq .snd (diagonal α.W)) (sectionM (scales x) α.W) 1 :=
    ⟨(seq_meets h₄ h₅.expr.1).weaken (by omega) (by omega),h₅.expr.2⟩
  have hs' : Supported α.W (scales x) := by rw [hs]; exact hw.supported
  have hs'' := hs'.res (of_regular hr)
  have hS := (resolvent_ok (h₂.cut ht ht) h₆ ht
    (section_resolves hs' (of_regular hr))).atMost (k := 8) (by decide)
  obtain ⟨r,Q,hQ,hq⟩ := pivot_ok h₁ h₃ hS hs'' hy hz ht
  have hS' := hS.expr.2.mono (roof_mono n H G b (show 8 ≤ 13 by decide))
  have hv : b ≤ roof n H G b 13 := roof_mono n H G b (Nat.zero_le 13)
  refine ⟨Q,⟨hs,hw,hr,hm,hn,r,hq⟩,
    ⟨hd.1.mono hv,hd.2.1.mono hv,hd.2.2.mono hv,hS',(hQ.atMost (k := 13) (by decide)).expr.2,hs'',hn,ht,hy,hz⟩,?_⟩
  have hq' := (hQ.atMost (k := 13) (by decide)).expr.1
  exact (pair_meets h₁.expr.1 (pair_meets h₂.expr.1 (pair_meets h₃.expr.1
    (pair_meets hS.expr.1 hq')))).weaken (by omega)
      (by have := roof_mono n H G b (show 8 ≤ 13 by decide)
          have hzz : roof n H G b 0 ≤ roof n H G b 13 := hv
          omega)

end Site
end Rank2.Large
