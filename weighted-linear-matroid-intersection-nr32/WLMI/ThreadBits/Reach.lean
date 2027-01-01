import WLMI.ThreadBits.TrimSize

/-! # The two matrix products used to read the visible prices -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.Model WLMI.Model.Build WLMI.Skin WLMI.Gauss WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m r : ℕ}

def padRates : Build K (fun z : Mat K (n+m) r × Mat K r (n+m) × Wt n =>
    (z.2.1,Skin.zeros z.2.2 m)) (500*(n+m+1)) := by
  let v := atom (.snd (X:=Mat K (n+m) r) (Y:=Mat K r (n+m) × Wt n)) (K:=K)
  apply Build.limit
  · exact pair v.proj₁ ((pair v.proj₂ (table (f:=fun _ (_ : Fin m) => (0:ℝ))
      (atom .zero))).seq (catCode n m))
  · ring_nf; omega

end WLMI.ThreadBits.Wide
end
mirror_code WLMI.ThreadBits.Wide.padRates

noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

abbrev reachIn (C : Machine K) (n m r : ℕ) := Twin.pair (Inverse.matLink C (n+m) r)
  (Twin.pair (Inverse.matLink C r (n+m)) (Shape.wt n))
abbrev result (C : Machine K) (r : ℕ) := Twin.pair (Inverse.matLink C r r) (Shape.wt r)

theorem query {T : Kit K n r t} (ht : Returning C F T) (Y : Mat K r n) (w : Wt n)
    (h : Table C.g Y b) :
    Runs C (queryFee C F r b) (tree T.lens.code.program)
      ((Picker.matrixWeight C n r).repr (Y,w)) ((result C r).repr (T.lens.find Y w)) := by
  obtain ⟨_,_,_,_,_,⟨hl,_⟩,_⟩ := ht.mirror
  exact ⟨ht.query Y w h,C.repr (p:=T.lens.code) hl (Y,w)⟩

def reachFee (C : Machine K) (F : MM.Family a a a (a+a+d)) (r b : ℕ) :=
  max (queryFee C F r b) (Product.fee C F.rule (r+r) b)

variable {T : Kit K (n+m) r t}

theorem peak_plain (C : Machine K) (n k : ℕ) (x : V) :
    C.safe k (tree (Model.Build.peakCode (K:=K) (n:=n)).program) x := by
  apply C.fold_all (C.free rfl); intro i y
  rw [Start.uncast]
  · exact C.free rfl
  · funext z; simp only [max_def]

theorem focus_plain (C : Machine K) (n r k : ℕ) (x : V) :
    C.safe k (tree (Skin.focusCode (K:=K) (n:=n) (r:=r)).program) x := by
  apply C.table; intro i
  exact C.seq (C.free rfl) (peak_plain C _ _ _)

theorem max_plain (C : Machine K) (n k : ℕ) (x : V) :
    C.safe k (tree (Skin.maxCode (K:=K) (n:=n)).program) x := by
  apply C.table; intro i
  rw [Start.uncast]
  · exact C.free rfl
  · funext z; simp only [max_def]

theorem reach (ht : Returning C F T) (X : Mat K (n+m) r) (Y : Mat K r (n+m))
    (w : Wt n) (hx : Table C.g X b) (hy : Table C.g Y b) :
    Runs C (reachFee C F r b) (tree (reachCode (n:=n) (m:=m) T).program)
      ((reachIn C n m r).repr (X,Y,w)) ((Shape.wt m).repr (Skin.reach T.lens X Y w)) := by
  refine ⟨?_,C.repr (p:=reachCode T)
    (Twin.Proofs.WLMI.Skin.reachCode C.link T T ht.mirror) (X,Y,w)⟩
  let W := T.lens.find Y (zeros w m)
  apply Runs.use (.prod ((reachIn C n m r).repr (X,Y,w)) ((result C r).repr W))
  · apply Runs.pair
    · exact Inverse.copy C _
    · apply Runs.seq (y:=(Picker.matrixWeight C (n+m) r).repr (K:=ℚ) (Y,zeros w m))
      · exact ⟨C.free rfl,C.repr (p:=padRates)
          (Twin.Proofs.WLMI.ThreadBits.Wide.padRates C.link) (X,Y,w)⟩
      · exact (query ht Y _ hy).mono (le_max_left ..)
  · apply C.seq _ (C.free rfl)
    apply C.seq _ (focus_plain C _ _ _ _)
    apply C.pair _ (C.free rfl)
    apply Runs.use (.prod (C.matrix X) (C.matrix W.1))
    · apply Runs.plain; rfl; threadOut C
      rfl
    · exact C.mono (ht.one.front X W.1 hx) (le_max_right ..)

abbrev seeIn (C : Machine K) (n m r : ℕ) :=
  Twin.pair (board C (n+m) r) (Shape.price n)

theorem see (ht : Returning C F T) (D : Board K (n+m) r) (p : Price n) (h : Held C (n+m) r b j D) :
    Runs C (reachFee C F r b) (tree (seeCode (n:=n) (m:=m) T).program)
      ((seeIn C n m r).repr (D,p)) ((Shape.wt m).repr (Skin.see T.lens D p)) := by
  refine ⟨?_,C.repr (p:=seeCode T)
    (Twin.Proofs.WLMI.Skin.seeCode C.link T T ht.mirror) (D,p)⟩
  apply C.seq _ (max_plain C _ _ _)
  apply C.pair
  · apply Runs.use ((reachIn C n m r).repr (K:=ℚ) (D.X,D.Y,Board.rd p))
    · apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
        rfl
      · apply Runs.pair
        · apply Runs.plain; rfl; threadOut C
          rfl
        · exact (Inverse.right C _ _).seq
            ⟨C.free rfl,C.repr (p:=redCode) (Twin.Proofs.WLMI.Skin.redCode C.link) p⟩
    · exact (reach ht _ _ _ h.front h.back).check
  · apply Runs.use ((reachIn C n m r).repr (K:=ℚ) (D.Z,D.link,Board.bl p))
    · apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
        rfl
      · apply Runs.pair
        · exact (Inverse.left C _ _).seq
            ⟨C.free rfl,C.repr (p:=linkCode) (Twin.Proofs.WLMI.Skin.linkCode C.link) D⟩
        · exact (Inverse.right C _ _).seq
            ⟨C.free rfl,C.repr (p:=blueCode) (Twin.Proofs.WLMI.Skin.blueCode C.link) p⟩
    · exact (reach ht _ _ _ h.spare
        (raiseTable (map C D.slots D.active) (Nat.zero_le _))).check

end WLMI.ThreadBits.Wide
