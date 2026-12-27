import WLMI.ThreadBits.Renew

/-! # Sizes of newly allocated board panels, including unused padding slots -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag Matrix
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n r t b k a d s c l u j : ℕ} {C : Machine K}

theorem cols (C : Machine K) (f : Fin r → Fin n) :
    Table C.g (Wood.cols (K:=K) f) 0 := by
  refine ⟨1,one_ne_zero,C.g.one,fun i j => ?_⟩
  rw [one_mul,Wood.cols,Matrix.of_apply]
  split
  · exact C.g.one
  · exact C.g.zero _

theorem map (C : Machine K) (f : Fin r → Fin n) (p : Colors n) :
    Table C.g (Wood.map (K:=K) f p) 0 := by
  refine ⟨1,one_ne_zero,C.g.one,fun i j => ?_⟩
  rw [one_mul,Wood.map,Matrix.of_apply]
  split
  · split
    · exact C.g.one
    · exact C.g.zero _
  · exact C.g.zero _

theorem neg {A : Mat K n r} (h : Table C.g A b) : Table C.g (-A) b := by
  obtain ⟨p,hp,hp',ep⟩ := h
  refine ⟨p,hp,hp',fun i j => ?_⟩
  rw [Matrix.neg_apply,mul_neg]
  exact C.g.neg (ep i j)

theorem diffCoef {A : Pack K n r} {y : Flag.Vec K n} (p : Colors n)
    (h : Letters C.g A.2.2 j) (hy : Letters C.g y j) :
    Letters C.g (Skin.diffCoef A p y) (deltaBits C j) := by
  obtain ⟨q,hq,hq',eq⟩ := diff hy h
  refine ⟨q,hq,hq',fun i => ?_⟩
  rw [Skin.diffCoef]
  split
  · rwa [mul_one]
  · exact eq i

theorem patch {x y : Flag.Vec K n} (p : Colors n) (hx : Letters C.g x j) (hy : Letters C.g y j) :
    Letters C.g (fun i => if p i then x i else y i) (j+j+C.g.loss) := by
  obtain ⟨t,ht,ht',et⟩ := hx
  obtain ⟨q,hq,hq',eq⟩ := hy
  refine ⟨t*q,mul_ne_zero ht hq,C.g.times ht' hq',fun i => ?_⟩
  dsimp only
  split
  · rw [mul_right_comm]; exact C.g.times (et i) hq'
  · rw [mul_assoc]; exact C.g.times ht' (eq i)

def panel (C : Machine K) (n r b j : ℕ) :=
  Woodbury.resultBits C n (r+r) (b+0+C.g.loss) (scaledBits C b j+0+C.g.loss)

structure Whole (C : Machine K) (n r b j : ℕ) (D : Board K n r) : Prop where
  front : Table C.g D.X (panel C n r b j)
  back : Table C.g D.Y b
  spare : Table C.g D.Z (panel C n r b j)
  diagonal : Letters C.g D.beta (j+j+C.g.loss)

theorem setupWhole (A : Pack K n r) (p : Colors n) (y : Flag.Vec K n) (f : Fin r → Fin n)
    (ha : PackOK C.g j b A) (hy : Letters C.g y j) :
    Whole C n r b j (Skin.setup A p y f) := by
  obtain ⟨hx,hz⟩ := sides ha
  have h : Table C.g (A.2.1*diagonal (Skin.diffCoef A p y)) (scaledBits C b j) :=
    hz.scale (diffCoef p ha.2 hy)
  have h₁ := Woodbury.side hx (cols C f)
  have h₂ := Woodbury.stack h (neg (map C f p))
  have hh := Woodbury.result h₁ h₂
  exact ⟨hh.select (lo r),hz,hh.select (hi r),patch p ha.2 hy⟩

end WLMI.ThreadBits.Wide
