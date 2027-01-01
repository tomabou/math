import WLMI.Delay.SparseCarry

/-! # One step with an amortized charge on the reference execution -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

abbrev Env (n l : ℕ) := Wt n × Wt n × Bits n l
abbrev StepIn := Env n l × Job J

def askCode (L : ℕ) : Build K (fun x : StepIn J =>
    ((x.1.2.2,x.2.1,x.2.2.1),decideMove J L x.1.1 x.1.2.1 x.2.1 x.2.2.2))
    (150+3*editFee h l*r) := by
  apply Build.limit
  · apply pair
    · scalar
    · apply Build.seq (q := decideCode J L)
        (f := fun z : StepIn J => (z.1.1,z.1.2.1,z.2.1,z.2.2.2)); scalar
  · omega

def stepCode (L T : ℕ) (M : Shapes) : Cmd K (StepIn J) (Return J) :=
  .seq (askCode J L).program (dispatch J L T M)

def value (L T : ℕ) (o : Maps r n) (w : Bits n l) (u : Cursor K r n) : Job J :=
  (encode J L T o u.1 w,u.2)

def stepRun (L T : ℕ) (M : Shapes) (p q : Wt n) (w : Bits n l) (x : Job J) :=
  (stepCode J L T M).run ((p,q,w),x)

def bank (L : ℕ) (M : Shapes) (h l : ℕ) (z : Thin K r n) :=
  reserve M h l z.1 + alive L z.U * (editFee h l*n)

def workRate (r h l : ℕ) := 600+4*editFee h l*r
def moveRate (M : Shapes) (h l n r : ℕ) := perPivot M h l n r+editFee h l*n

variable {u : Mode r n}

theorem step_ok (M : Shapes) (hz : Kept L T p o z) (hl : 0 < L)
    (hr : Running D F p q L T (z.frame,d,u)) :
    let g := ideal L p q z u
    let v := carry T z d g
    Likely (fun w : Bits n l =>
      let out := stepRun J L T M p q w (value J L T o w (z,d,u))
      out.1 = output J L T o w v ∧ out.2 + 3 + bank L M h l (current v) ≤
        workRate r h l+piv g*moveRate M h l n r+bank L M h l z) (risk r n) := by
  apply (decide_ok J hz hr.good u).map
  intro w hw
  have hg := fits hr
  have hv := carry_kept hz hl hg
  obtain ⟨he,ht⟩ := (askCode J L).spec ((p,q,w),value J L T o w (z,d,u))
  dsimp only [value] at he ht ⊢
  rw [hw] at he
  simp only [stepRun,stepCode,Cmd.run,addCost,he]
  have hd := dispatch_ok J M hz hl hg w
  refine ⟨hd.1,?_⟩
  have hi := hd.2
  have hj := Nat.mul_le_mul_right (editFee h l*n) hv.2
  rw [add_mul,add_mul] at hj
  unfold bank workRate moveRate
  have ht' := Nat.mul_assoc 3 (editFee h l) r
  rw [mul_add (piv ..),Nat.mul_assoc 4]
  omega

end WLMI.Sparse
end

/-! # A complete blocking search coupled to one deterministic trace -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

variable {u : Mode r n}

theorem loop_ok (M : Shapes) (hl : 0 < L) (hz : Kept L T p o z)
    (hr : Running D F p q L T (z.frame,d,u)) (hk : remaining L (z.frame,d,u) < k) :
    ∃ v : Thin K r n, Kept L T p o v ∧
    loop (Layer.advance L T p q) k (z.frame,d,u) = Option.some v.frame ∧
    Likely (fun w : Bits n l =>
      let out := loopRun (stepRun J L T M p q w) k (value J L T o w (z,d,u))
      out.1 = Option.some (encode J L T o v w) ∧
      out.2+bank L M h l v ≤ 1+k*workRate r h l+
        pivots L T p q k (z.frame,d,u)*moveRate M h l n r+bank L M h l z) (k*risk r n) := by
  induction k generalizing z d u with
  | zero => omega
  | succ k ih =>
    obtain ⟨ha,hb⟩ := carry_ok (p := p) (q := q) hz hl hr.valid u d
    have hx := step_ok J M hz hl hr
    have hy := (carry_kept hz hl (fits hr)).1
    dsimp only at hx
    cases he : carry T z d (ideal L p q z u) with
    | inr v =>
      rw [he] at ha hx hy
      change Sum.inr v.frame = _ at ha
      refine ⟨v,hy,by rw [loop,← ha],?_⟩
      apply (hx.loosen (show risk r n ≤ (k+1)*risk r n from
        Nat.le_mul_of_pos_left _ (by omega))).map
      intro w hw
      rw [loopRun]
      rw [hw.1]
      have ht := hw.2
      dsimp only [output,addCost,current] at ht ⊢
      rw [pivots,← ha,← hb,Nat.succ_mul]
      exact ⟨rfl,by simp only [add_zero]; omega⟩
    | inl c =>
      rcases c with ⟨z',d',u'⟩
      rw [he] at ha hx hy
      change Sum.inl (z'.frame,d',u') = _ at ha
      have hp := hr.progress ha.symm
      have hk' : remaining L (z'.frame,d',u') < k := by have := hp.less; omega
      change Kept L T p o z' at hy
      obtain ⟨v,hv,hv',hh⟩ := ih hy hp.run hk'
      refine ⟨v,hv,by rw [loop,← ha];exact hv',?_⟩
      rw [Nat.succ_mul k (risk r n),Nat.add_comm (k*risk r n)]
      apply (hx.and hh).map
      rintro w ⟨hw,hw'⟩
      rw [loopRun,hw.1]
      refine ⟨hw'.1,?_⟩
      have ht := hw.2
      have ht' := hw'.2
      dsimp only [output,addCost,current,value] at ht ht' ⊢
      rw [pivots,← ha,← hb,Nat.succ_mul,add_mul]
      dsimp only
      omega

end WLMI.Sparse
end

/-! # Sort active targets once at the start, recover the heights at the end -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

def orders (p : Wt n) (z : Thin K r n) : Maps r n :=
  (arrange (byRank (K := K)) (J.pos.trans_le J.size) (p,z.C),
    arrange (byRank (K := K)) J.pos (neg z.Y,z.V))

theorem initial (hz : Honest z.1) (L T : ℕ) (p : Wt n) :
    Kept L T p (orders J p z) z :=
  ⟨hz,ranked _ _ _ _,ranked _ _ _ _⟩

def unpack (v : State J) : Thin K r n := (v.1.1,v.1.2.1,J.H.get v.1.2.2)

theorem unpack_ok (L T : ℕ) (o : Maps r n) (z : Thin K r n) (w : Bits n l) :
    unpack J (encode J L T o z w) = z := by
  simp only [unpack,encode,pack,J.H.read_all,Thin.C]

def packCode : Build K (pack J) (20+100*(h+1)*n) := by
  apply Build.limit
  · exact pair (atom .fst) (pair (atom .snd).proj₁ ((atom .snd).proj₂.seq J.H.make))
  · omega

def unpackCode : Build K (unpack J) (30+n*(100*(h+1)+3)) := by
  apply Build.limit
  · exact pair (atom .fst).proj₁ (pair (atom .fst).proj₂.proj₁
      ((atom .fst).proj₂.proj₂.seq J.H.unload))
  · omega

include J in
theorem height_le : levels n ≤ h ∧ levels r ≤ h :=
  ⟨(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr J.height,
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (J.size.trans J.height)⟩

abbrev InitIn (K : Type) (r n l : ℕ) := Env n l × Thin K r n

def orderCode : Build K (fun z : InitIn K r n l => orders J z.1.1 z.2)
    (7000*(h+1)*n) := by
  apply Build.limit
  · unfold orders
    apply pair
    · apply Build.seq (q := arrangeCode byRank (J.pos.trans_le J.size))
        (f := fun z : InitIn K r n l => (z.1.1,z.2.C))
      unfold Thin.C; scalar
    · apply Build.seq (q := arrangeCode byRank J.pos)
        (f := fun z : InitIn K r n l => (neg z.2.Y,z.2.V))
      apply pair
      · unfold neg Thin.Y
        apply table; apply rsub
        · exact atom .zero
        · scalar
      · unfold Thin.V; scalar
  · have ha := Nat.mul_le_mul_right n (height_le J).1
    have hb := Nat.mul_le_mul (height_le J).2 J.size
    have hc := J.size
    have hd := J.pos
    ring_nf at ha hb ⊢
    omega

def setupFee (h l n r : ℕ) := 11000000*scaleFactor h l*n*r

def initCode (L T : ℕ) : Build K (fun z : InitIn K r n l =>
    ((encode J L T (orders J z.1.1 z.2) z.2 z.1.2.2,1,none) : Job J))
    (setupFee h l n r) := by
  apply Build.limit
  · apply equal (f := fun z : InitIn K r n l =>
      ((pack J z.2,allData J L T (pack J z.2) (orders J z.1.1 z.2) z.1.2.2),1,none))
    · apply pair
      · apply pair
        · exact (atom .snd).seq (packCode J)
        · apply Build.seq (q := allCode J L T)
            (f := fun z : InitIn K r n l => (pack J z.2,orders J z.1.1 z.2,z.1.2.2))
          exact pair ((atom .snd).seq (packCode J))
            (pair (orderCode J) (atom .fst).proj₂.proj₂)
      · exact pair (atom .oneNat) (atom .nil)
    · intro z; rw [allData_pack]; rfl
  · have he := J.pos.trans_le J.size
    have ha := Nat.le_mul_of_pos_right n J.pos
    have hb := Nat.mul_le_mul_left h ha
    unfold setupFee rebuildCost scaleFactor
    ring_nf at ha hb ⊢; omega

end WLMI.Sparse
end
