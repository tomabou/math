import WLMI.ThreadBits.BoardSize

/-! # All products in the mixed-basis board construction -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag Matrix
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n r t b k a d s c l u j : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}
variable {T : Kit K n r t}

abbrev positions (n r : ℕ) := vec (Fin r) (same (A:=Fin n))
abbrev board (C : Machine K) (n r : ℕ) := Twin.pair (Inverse.matLink C n r)
  (Twin.pair (Inverse.matLink C r n) (Twin.pair (Inverse.matLink C n r)
    (Twin.pair (positions n r) (Twin.pair (Dense.colors n) (vec (Fin n) C.link)))))
abbrev baseIn (C : Machine K) (n r : ℕ) := Twin.pair (pack C n r)
  (Twin.pair (Dense.colors n) (Twin.pair (vec (Fin n) C.link) (positions n r)))

def buildFee (C : Machine K) (F : MM.Family a a a (a+a+d)) (n r b j : ℕ) :=
  max b (Woodbury.bothFee C F n r b 0 (scaledBits C b j) 0)

theorem makeCols (C : Machine K) (f : Fin r → Fin n) :
    Runs C k (tree (Wood.colsCode (K:=K) (n:=n) (r:=r)).program)
      ((positions n r).repr f) (C.matrix (Wood.cols f)) :=
  ⟨C.free rfl,C.repr (p:=Wood.colsCode) (Twin.Proofs.WLMI.Wood.colsCode C.link) f⟩

theorem makeMap (C : Machine K) (f : Fin r → Fin n) (p : Colors n) :
    Runs C k (tree (Wood.mapCode (K:=K) (n:=n) (r:=r)).program)
      (.prod ((positions n r).repr f) ((Dense.colors n).repr p)) (C.matrix (Wood.map f p)) :=
  ⟨C.free rfl,C.repr (p:=Wood.mapCode) (Twin.Proofs.WLMI.Wood.mapCode C.link) (f,p)⟩

theorem neg_plain (C : Machine K) (n r : ℕ) (k : ℕ) (x : V) :
    C.safe k (tree (Wood.negCode (K:=K) (n:=n) (r:=r)).program) x := by
  apply C.table; intro i
  apply C.table; intro j
  rw [Start.uncast]
  · exact C.free rfl
  · funext z; simp only [Matrix.neg_apply,← zero_sub]

theorem setup (ht : Ready C F T) (A : Pack K n r) (p : Colors n) (y : Flag.Vec K n)
    (f : Fin r → Fin n) (ha : PackOK C.g j b A) (hy : Letters C.g y j) :
    Runs C (buildFee C F n r b j) (tree (Skin.setupCode T).program)
      ((baseIn C n r).repr (A,p,y,f)) ((board C n r).repr (Skin.setup A p y f)) := by
  refine ⟨?_,C.repr (p:=Skin.setupCode T)
    (Twin.Proofs.WLMI.Skin.setupCode C.link T T ht.mirror) (A,p,y,f)⟩
  obtain ⟨hx,hz⟩ := sides ha
  let v := Skin.diffCoef A p y
  let Y := A.2.1 * diagonal v
  have hY : Table C.g Y (scaledBits C b j) := hz.scale (diffCoef p ha.2 hy)
  let V := -Wood.map (K:=K) f p
  let U := Wood.cols (K:=K) f
  apply C.seq
  · apply C.pair
    · exact C.free rfl
    · apply Runs.use ((Woodbury.both C n r).repr (K:=ℚ) (A.1,U,Y,V))
      · apply Runs.pair
        · apply Runs.plain; rfl; threadOut C
          rfl
        · apply Runs.pair
          · apply Runs.seq (y:=(positions n r).repr (K:=ℚ) f)
            · apply Runs.plain; rfl; threadOut C
              rfl
            · exact makeCols C f
          · apply Runs.pair
            · apply Runs.seq (y:=.prod (C.matrix A.2.1) (Start.field C v))
              · apply Runs.pair
                · apply Runs.plain; rfl; threadOut C
                  rfl
                · exact ⟨C.free rfl,C.repr (p:=deltaPack)
                    (Twin.Proofs.WLMI.ThreadBits.Wide.deltaPack C.link) (A,p,y,f)⟩
              · exact (Start.scale A.2.1 v hz).mono (le_max_left ..)
            · apply Runs.seq (y:=C.matrix (Wood.map (K:=K) f p))
              · apply Runs.seq (y:=.prod ((positions n r).repr f) ((Dense.colors n).repr p))
                · apply Runs.plain; rfl; threadOut C
                  rfl
                · exact makeMap C f p
              · exact ⟨neg_plain C _ _ _ _,C.repr (p:=Wood.negCode)
                  (Twin.Proofs.WLMI.Wood.negCode C.link) (Wood.map f p)⟩
      · exact C.mono (ht.two hx (cols C f) hY (neg (map C f p))) (le_max_right ..)
  · exact C.free rfl

end WLMI.ThreadBits.Wide
