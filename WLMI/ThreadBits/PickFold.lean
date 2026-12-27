import WLMI.ThreadBits.PickMerge

/-! # The pivot panel loop is closed under all current lists of indices -/
noncomputable section
namespace WLMI.ThreadBits.Picker
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Normalize WLMI.PivotBits.TraceCheck
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l g : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

abbrev matrixWeight (C : Machine K) (n r : ℕ) := Twin.pair (Inverse.matLink C r n) (Shape.wt n)
variable {E : Rect K r (r+r) t} {O : Reduce.Sort.Routine K n (r+r) g}

theorem step {u : Twin.Tree} {x : V} {v : Panel n r}
    (h : Runs C k u x ((Wide.positions n r).repr v)) :
    C.safe k u x ∧ ∃ w : Panel n r, C.out u x = (Wide.positions n r).repr w :=
  ⟨h.check,v,h.value⟩

theorem collect_safe (L : Laws C) (d : Fin n) (f : Format C E O k b)
    (A : Mat K r n) (w : Wt n) (h : Table C.g A b) (p : ℕ) :
    C.safe k (tree (collectCode (b:=p) d E O).program) ((matrixWeight C n r).repr (A,w)) := by
  apply L.fold (fun _ y => ∃ v : Panel n r, y = (Wide.positions n r).repr v)
  · exact C.free rfl
  · exact ⟨fun _ => d, C.repr (p:=init d)
      (Twin.Proofs.WLMI.ThreadBits.Picker.init C.link d) (A,w)⟩
  intro j hj y _hy
  obtain ⟨v,rfl⟩ := _hy
  let i := (⟨j,hj⟩ : Fin p)
  let u : Panel n r := Reduce.interval d i
  have hr := mix d f A w v u h
  let out := Normalize.merge d E O A w v u
  apply step (v:=out)
  apply Runs.seq (y:=(merging C n r).repr (K:=ℚ) (A,w,v,u))
  · apply Runs.pair
    · apply Runs.plain; rfl; threadOut C
      rfl
    · apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
        rfl
      · apply Runs.pair
        · apply Runs.plain; rfl; threadOut C
        · apply Runs.seq (y:=.nat j)
          · apply Runs.plain; rfl; threadOut C
          · exact ⟨C.free rfl,C.repr (p:=Reduce.intervalCode d)
              (Twin.Proofs.WLMI.Reduce.intervalCode C.link d) i⟩
  · exact hr

theorem negate_plain (C : Machine K) (n k : ℕ) (x : V) :
    C.safe k (tree (negateCode (K:=K) (n:=n)).program) x := by
  apply C.table; intro i
  rw [Start.uncast]
  · exact C.free rfl
  · funext z; simp only [Pi.neg_apply,← zero_sub]

theorem select_safe (L : Laws C) (d : Fin n) (f : Format C E O k b)
    (A : Mat K r n) (w : Wt n) (h : Table C.g A b) (p : ℕ) :
    C.safe k (tree (selectCode (b:=p) d E O).program) ((matrixWeight C n r).repr (A,w)) := by
  apply Runs.use ((matrixWeight C n r).repr (K:=ℚ) (A,-w))
  · apply Runs.pair
    · exact Inverse.left C _ _
    · apply Runs.seq (y:=(Shape.wt n).repr (K:=ℚ) w)
      · exact Inverse.right C _ _
      · exact ⟨negate_plain C n k _,C.repr (p:=negateCode)
          (Twin.Proofs.WLMI.Normalize.negateCode C.link) w⟩
  · exact collect_safe L d f A (-w) h p

end WLMI.ThreadBits.Picker
