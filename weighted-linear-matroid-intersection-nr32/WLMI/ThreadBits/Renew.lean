import WLMI.ThreadBits.Differences

/-! # Reprojecting a pair of thin factors on every tape -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag Matrix
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n r t b k a d s c l u j : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}
variable {T : Kit K n r t}

abbrev pack (C : Machine K) (n r : ℕ) :=
  Twin.pair (Inverse.matLink C n r) (Twin.pair (Inverse.matLink C r n) (vec (Fin n) C.link))

def deltaBits (C : Machine K) (j : ℕ) := j+j+C.g.loss+1
def scaledBits (C : Machine K) (b j : ℕ) := b+deltaBits C j+C.g.loss
def renewFee (C : Machine K) (F : MM.Family a a a (a+a+d)) (n r b j : ℕ) :=
  max b (Woodbury.fee C F (r+r) n b (scaledBits C b j))

theorem diff {x y : Flag.Vec K n} (hx : Letters C.g x j) (hy : Letters C.g y j) :
    Letters C.g (x-y) (deltaBits C j) := by
  obtain ⟨p,hp,hp',ep⟩ := hx
  obtain ⟨q,hq,hq',eq⟩ := hy
  refine ⟨p*q,mul_ne_zero hp hq,C.g.mono (Nat.le_succ _) (C.g.times hp' hq'),?_⟩
  intro i
  rw [Pi.sub_apply,mul_sub,sub_eq_add_neg,mul_right_comm p q (x i),mul_assoc p q (y i)]
  exact C.g.plus (C.g.times (ep i) hq') (C.g.neg (C.g.times hp' (eq i)))

theorem sides {A : Pack K n r} (h : PackOK C.g j b A) :
    Table C.g A.1 b ∧ Table C.g A.2.1 b := ⟨h.entries.1.select Sum.inr,h.entries.2⟩

theorem renew (ht : Ready C F T) (A : Pack K n r) (x : Flag.Vec K n)
    (ha : PackOK C.g j b A) (hx : Letters C.g x j) :
    Runs C (renewFee C F n r b j) (tree (Skin.renewCode T).program)
      (.prod ((pack C n r).repr A) (Start.field C x)) ((pack C n r).repr (Skin.renew A x)) := by
  refine ⟨?_,C.repr (p:=Skin.renewCode T)
    (Twin.Proofs.WLMI.Skin.renewCode C.link T T ht.mirror) (A,x)⟩
  obtain ⟨hu,hv⟩ := sides ha
  let Y := A.2.1 * diagonal (x-A.2.2)
  have hy : Table C.g Y (scaledBits C b j) := hv.scale (diff hx ha.2)
  apply C.pair
  · apply Runs.use (.prod (C.matrix A.1) (C.matrix Y))
    · apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
        rfl
      · apply Runs.seq (y:=.prod (C.matrix A.2.1) (Start.field C (x-A.2.2)))
        · apply Runs.pair
          · apply Runs.plain; rfl; threadOut C
            rfl
          · exact ⟨C.free rfl,C.repr (p:=delta)
              (Twin.Proofs.WLMI.ThreadBits.Wide.delta C.link) (A,x)⟩
        · exact (Start.scale A.2.1 _ hv).mono (le_max_left ..)
    · exact C.mono (Woodbury.duo ht.one hu hy) (le_max_right ..)
  · exact C.free rfl

end WLMI.ThreadBits.Wide
