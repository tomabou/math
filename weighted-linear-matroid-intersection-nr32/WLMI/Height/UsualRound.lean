import WLMI.Height.SafeRound

/-! # Success and work bounds for the guarded randomized program -/
noncomputable section
namespace WLMI.Height.Test
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build WLMI.LV
variable {K : Type} [Field K] [DecidableEq K] {n m r R l t u b c e : ℕ}
  {s : Alphabet K l} {a h : Colors (n+m)} {w : Wt (n+m)} {d : Memo n} {ρ H L M : ℝ}

theorem start_ok (T : Kit K n r t) (R : ℕ) {z : WLMI.Input K r n} {f : Fin r → Fin n}
    (hs : Distinct s) (ha : Reduce.Coordinates z.1 f) (hb : Reduce.Coordinates z.2.1 f) :
    (randomize (openedCode T R)).Gives l (s,z) n (2*Skin.Final.openFee n R t l)
      (accept (Skin.Final.Issued s z)) := by
  apply randomize_ok
  apply (initialGate hs ha hb).map
  rintro v ⟨hd,hw⟩
  refine ⟨_,?_,_,hw,rfl⟩
  exact checked_iff.mpr ⟨decide_eq_true hd,rfl⟩

section
variable (T : Glass K (n+m) t) {A : Family K (n+m)}

theorem sendD_ok (hs : Distinct s) (ha : law A (pick a)) :
    (randomize (sendDCode T)).Gives l (s,A,w,h,ρ) (firstRisk n m)
      (5500*(n+m+1)^2+200*(n+m)*l+2*t) (accept (Flag.invited s A a h w ρ)) := by
  apply randomize_ok
  apply (denseProjection (n:=n) (m:=m) hs ha).map
  rintro v ⟨hd,hh⟩
  refine ⟨_,?_,_,hh,rfl⟩
  exact checked_iff.mpr ⟨decide_eq_true hd,rfl⟩

theorem replyD_ok (q : ℕ)
    (hs : Distinct s) (ht : m+m < 2^l) (ha : law A (pick a))
    (hd : Flag.found A w a h L (2^e*ρ) M d) (hr : 0 ≤ ρ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ ρ) (hm : 2^q*ρ*(2*n:ℝ) ≤ M) :
    (randomize (replyDCode T q e)).Gives l ((s,A,w,h,ρ),d) (lastRisk n m)
      (85000*(n+m+1)^2+200*m*l+6*t+20*q+20*e)
      (accept (fun y => Worked A w a h y (max L ρ) (2^e*ρ+2*ρ) (2^q*ρ-(2^e*ρ+2*ρ)))) := by
  obtain ⟨D,hD,hh⟩ := hd
  apply randomize_ok
  have hn : (Fintype.card (Color (Fin n)) : ℝ) = 2*n := by
    simp only [Color,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hp := denseLift (h:=h) (w:=w) (C:=2^q*ρ) (v:=letter s) hs
    (by rw [word_card]; exact ht) ha hD hh (by positivity) (by positivity) hr hw (by rw [hn]; exact hm)
  apply hp.map
  rintro v ⟨hg,hy⟩
  refine ⟨_,?_,hy⟩
  unfold replyD
  rw [checked_iff,dense_iff]
  exact ⟨hg,rfl⟩

theorem roundD_ok {p : DenseChild K n l} (q : ℕ)
    (hs : Distinct s) (ht : m+m < 2^l) (ha : Aim (law A) w a H) (hr : 0 ≤ ρ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ ρ) (hm : 2^q*ρ*(2*n:ℝ) ≤ M)
    (hp : ∀ D, Aim (law D) (headV (n:=n) (m:=m) w) (headV a) (H+m*ρ) →
      p.Gives l (s,D,headV w,headV h,ρ) b c
        (accept (fun d => Flag.Success (law D) (headV w) (headV a) (headV h) d L (2^e*ρ) M))) :
    (roundD T p q e).Gives l (s,A,w,h,ρ) (Flag.downRisk n m+b)
      (3*Flag.downWork n m l t q e+c)
      (accept (fun y => Worked A w a h y (max L ρ) (2^e*ρ+2*ρ) (2^q*ρ-(2^e*ρ+2*ρ)))) := by
  have hf := bind_ok (sendD_ok T (h:=h) (w:=w) (ρ:=ρ) hs ha.live) (q:=p)
    (Q:=Flag.found A w a h L (2^e*ρ) M) (c:=b) (d:=c) (by
      rintro _ ⟨D,hD,rfl⟩
      apply (hp D (hD.aim ha hr hw)).weaken _ le_rfl le_rfl
      rintro _ ⟨d,rfl,hd⟩
      exact ⟨d,rfl,D,hD,hd⟩)
  apply Jet.Gives.loosen (bind_ok (retain_ok hf) (q:=randomize (replyDCode T q e))
    (c:=lastRisk n m) (d:=85000*(n+m+1)^2+200*m*l+6*t+20*q+20*e) ?_) _ _
  · rintro ⟨x,d⟩ ⟨hx,hd⟩
    change x = (s,A,w,h,ρ) at hx
    subst x
    exact replyD_ok T q hs ht ha.live hd hr hw hm
  · unfold Flag.downWork; ring_nf; omega
  · unfold Flag.downRisk
    have := first_count n m
    have := last_count n m
    omega

end

section
variable (T : Kit K (n+m) r t) (i : Fin (n+m)) (U : Lookup K n m u) {A : Pack K (n+m) r}

theorem sendW_ok (hs : Distinct s) (ha : law (view A) (pick a)) :
    (randomize (sendWCode T)).Gives l (s,A,w,h,ρ) (firstRisk n m)
      (7000*t+200*(n+m)*l) (accept (Skin.invited s A a h w ρ)) := by
  apply randomize_ok
  apply (wideProjection (n:=n) (m:=m) hs ha).map
  rintro v ⟨hd,hh⟩
  refine ⟨_,?_,_,hh,rfl⟩
  unfold sendW
  rw [checked_iff,downRank_iff]
  exact ⟨hd,rfl⟩

theorem replyW_ok (q : ℕ)
    (hs : Distinct s) (ht : m+m < 2^l) (ha : law (view A) (pick a))
    (hd : Flag.found (view A) w a h L (2^e*ρ) M d) (hr : 0 ≤ ρ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ ρ) (hm : 2^q*ρ*(2*n:ℝ) ≤ M) :
    (randomize (replyWCode T i U q e)).Gives l ((s,A,w,h,ρ),d) (lastRisk n m)
      (122000*t+u+200*m*l+20*q+20*e)
      (accept (partway s A w a h (max L ρ) (2^e*ρ+2*ρ) (2^q*ρ-(2^e*ρ+2*ρ)))) := by
  obtain ⟨D,hD,hh⟩ := hd
  apply randomize_ok
  have hn : (Fintype.card (Color (Fin n)) : ℝ) = 2*n := by
    simp only [Color,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hp := wideLift T.lens i (h:=h) (w:=w) (C:=2^q*ρ) (v:=letter s) hs
    (by rw [word_card]; exact ht) ha hD hh (by positivity) (by positivity) hr hw (by rw [hn]; exact hm)
  apply hp.map
  rintro v ⟨hg,hy⟩
  refine ⟨Skin.answer T i q e ((s,A,w,h,ρ),d) v,?_,rfl,hy⟩
  unfold replyW
  rw [checked_iff,wide_iff]
  exact ⟨hg,rfl⟩

theorem finishW_ok {D : Panel K (n+m) r}
    (hs : Distinct s) (hu : Worked (view A) w a h (unpack D) L H M) :
    (randomize (finishWCode T)).Gives l (s,D) (n+m) (8000*t+200*(n+m)*l)
      (accept (fun y => Worked (view A) w a h (showCut y) L H M)) := by
  apply randomize_ok
  apply (wideKeep hs hu).map
  rintro v ⟨hd,hv⟩
  refine ⟨_,?_,hv⟩
  unfold finishW
  rw [checked_iff,keepRank_iff]
  exact ⟨hd,rfl⟩

theorem roundW_ok {p : WideChild K n r l} (q : ℕ)
    (hs : Distinct s) (ht : m+m < 2^l) (ha : Aim (law (view A)) w a H) (hr : 0 ≤ ρ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ ρ) (hm : 2^q*ρ*(2*n:ℝ) ≤ M)
    (hp : ∀ D : Pack K n r, Aim (law (view D)) (headV (n:=n) (m:=m) w) (headV a) (H+m*ρ) →
      p.Gives l (s,D,headV w,headV h,ρ) b c
        (accept (fun d => Flag.Success (law (view D)) (headV w) (headV a) (headV h) d L (2^e*ρ) M))) :
    (roundW T i U p q e).Gives l (s,A,w,h,ρ) (Skin.downRisk (n+m)+b)
      (2*Skin.downWork (n+m) l t u q e+c)
      (accept (fun y => Worked (view A) w a h (showCut y)
        (max L ρ) (2^e*ρ+2*ρ) (2^q*ρ-(2^e*ρ+2*ρ)))) := by
  have hf := bind_ok (sendW_ok T (h:=h) (w:=w) (ρ:=ρ) hs ha.live) (q:=p)
    (Q:=Flag.found (view A) w a h L (2^e*ρ) M) (c:=b) (d:=c) (by
      rintro _ ⟨D,hD,rfl⟩
      apply (hp D (hD.aim ha hr hw)).weaken _ le_rfl le_rfl
      rintro _ ⟨d,rfl,hd⟩
      exact ⟨d,rfl,view D,hD,hd⟩)
  have hg := bind_ok (retain_ok hf) (q:=randomize (replyWCode T i U q e))
    (Q:=partway s A w a h (max L ρ) (2^e*ρ+2*ρ) (2^q*ρ-(2^e*ρ+2*ρ)))
    (c:=lastRisk n m) (d:=122000*t+u+200*m*l+20*q+20*e) (by
      rintro ⟨x,d⟩ ⟨hx,hd⟩
      change x = (s,A,w,h,ρ) at hx
      subst x
      exact replyW_ok T i U q hs ht ha.live hd hr hw hm)
  apply Jet.Gives.loosen (bind_ok hg (q:=randomize (finishWCode T))
    (c:=n+m) (d:=8000*t+200*(n+m)*l) ?_) _ _
  · rintro ⟨s',D⟩ ⟨hs',hu⟩
    change s' = s at hs'
    subst s'
    exact finishW_ok T hs hu
  · unfold Skin.downWork
    have hh := T.base
    ring_nf at hh ⊢; omega
  · unfold Skin.downRisk
    have hx := first_count n m
    have hy := last_count n m
    ring_nf at hx hy ⊢; omega

end
end WLMI.Height.Test
end
