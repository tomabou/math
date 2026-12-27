import WLMI.ThreadBits.PickSort

/-! # Every merge calls elimination on a column selection of its original input -/
noncomputable section
namespace WLMI.ThreadBits.Picker
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Normalize WLMI.PivotBits.TraceCheck
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l g : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

abbrev selection (C : Machine K) (n r m : ℕ) :=
  Twin.pair (Inverse.matLink C r n) (Wide.positions n m)

def Works (C : Machine K) (E : Rect K r m t) (k b : ℕ) :=
  ∀ A : Mat K r m, Table C.g A b →
    Runs C k (tree E.code.program) (C.matrix A) (C.matrix (E.inv A))

theorem trim_run {E : Rect K r m t} (i : Fin n) (he : Works C E k b)
    (hk : b ≤ k) (A : Mat K r n) (v : Panel n m) (h : Table C.g A b) :
    C.safe k (tree (trimCode i E).program) ((selection C n r m).repr (A,v)) := by
  apply C.seq _ (C.free (Wide.slots i))
  apply C.pair (C.free rfl)
  apply Runs.use (C.matrix (minor A v))
  · exact ⟨C.free rfl,C.repr (p:=minorCode) (Twin.Proofs.WLMI.Normalize.minorCode C.link) (A,v)⟩
  · have hm : Table C.g (minor A v) b := h.select v
    apply Runs.use (.prod (C.matrix (minor A v)) (C.matrix (E.inv (minor A v))))
    · exact (Inverse.copy C _).pair (he _ hm)
    · exact C.mono (Inverse.chosen C _ _ hm) hk

abbrev merging (C : Machine K) (n r : ℕ) := Twin.pair (Inverse.matLink C r n)
  (Twin.pair (Shape.wt n) (Twin.pair (Wide.positions n r) (Wide.positions n r)))
variable {E : Rect K r (r+r) t} {O : Reduce.Sort.Routine K n (r+r) g}


structure Format (C : Machine K) (E : Rect K r (r+r) t) (O : Reduce.Sort.Routine K n (r+r) g)
    (k b : ℕ) : Prop where
  elim : Works C E k b
  room : b ≤ k
  gauss : Twin.Records.WLMI.Gauss.Rect C.link E E
  routine : Twin.Records.WLMI.Reduce.Sort.Routine C.link O O
  simple : plain (tree O.code.program) = true

theorem mix (i : Fin n) (f : Format C E O k b) (A : Mat K r n) (w : Wt n)
    (v u : Panel n r) (h : Table C.g A b) :
    Runs C k (tree (mergeCode i E O).program) ((merging C n r).repr (A,w,v,u))
      ((Wide.positions n r).repr (Normalize.merge i E O A w v u)) := by
  refine ⟨?_,C.repr (p:=mergeCode i E O)
    (Twin.Proofs.WLMI.Normalize.mergeCode C.link i E E f.gauss O O f.routine) (A,w,v,u)⟩
  apply Runs.use ((selection C n r (r+r)).repr (K:=ℚ) (A,O.out w (Normalize.append v u)))
  · apply Runs.pair
    · exact Inverse.left C _ _
    · apply Runs.seq (y:=.prod ((Shape.wt n).repr w)
        ((Wide.positions n (r+r)).repr (Normalize.append v u)))
      · apply Runs.pair
        · apply Runs.plain; rfl; threadOut C
          rfl
        · apply Runs.seq (y:=.prod ((Wide.positions n r).repr v) ((Wide.positions n r).repr u))
          · apply Runs.plain; rfl; threadOut C
            rfl
          · exact ⟨C.free rfl,C.repr (p:=appendCode)
              (Twin.Proofs.WLMI.Normalize.appendCode C.link) (v,u)⟩
      · obtain ⟨ho,_⟩ := f.routine
        exact ⟨C.free f.simple,C.repr (p:=O.code) ho (w,Normalize.append v u)⟩
  · exact trim_run i f.elim f.room _ _ h

end WLMI.ThreadBits.Picker
