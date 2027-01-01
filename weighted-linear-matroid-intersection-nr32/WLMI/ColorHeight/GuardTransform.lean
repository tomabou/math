import WLMI.ColorHeight.GuardNormal
import WLMI.ThreadBits.PickLens

/-! # All instructions of the dense normalization procedure

The right operand of the final rectangular product is the original
second table, which suffices for the one-sided multiplication estimate.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits.Normal
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Normalize
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {r n t b k a g p : ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem transform (R : Rect K r r t) (P : MM.Product K r n r a)
    (hr : Picker.Works C R k b)
    (hp : ∀ A : Sq K r, ∀ Y : Mat K r n, Table C.g Y b → Product.Charged C k P A Y)
    (A : Mat K r n) (w : Wt n) (v : Normalize.Panel n r) (h : Table C.g A b) :
    C.safe k (tree (transformCode R P).program)
      (.prod ((Picker.matrixWeight C n r).repr (A,w)) ((Wide.positions n r).repr v)) := by
  apply C.pair _ (C.free rfl)
  apply Runs.use (.prod (C.matrix (R.inv (minor A v))) (C.matrix A))
  · apply Runs.pair
    · apply Runs.seq (y:=C.matrix (minor A v)) _ (hr _ (h.select v))
      apply Runs.seq (y:=.prod (C.matrix A) ((Wide.positions n r).repr v))
      · exact Runs.pair ((Inverse.left C _ _).seq (Inverse.left C _ _)) (Inverse.right C _ _)
      · exact ⟨C.free rfl,C.repr (p:=minorCode)
          (Twin.Proofs.WLMI.Normalize.minorCode C.link) (A,v)⟩
    · exact (Inverse.left C _ _).seq (Inverse.left C _ _)
  · exact hp _ _ h

theorem run (L : Laws C) (R : Rect K r r t) (P : MM.Product K r n r a)
    (d : Fin n) (E : Rect K r (r+r) g) {c : ℕ} (O : Reduce.Sort.Routine K n (r+r) c)
    (f : Picker.Format C E O k b)
    (hr : Picker.Works C R k b)
    (hp : ∀ A : Sq K r, ∀ Y : Mat K r n, Table C.g Y b → Product.Charged C k P A Y)
    (A : Mat K r n) (w : Wt n) (h : Table C.g A b) (p : ℕ) :
    C.safe k (tree (normalCode (b:=p) R d E O P).program)
      ((Picker.matrixWeight C n r).repr (A,w)) := by
  let v := Normalize.select d E O p A w
  apply Runs.use _ _ (transform R P hr hp A w v h)
  exact Runs.pair (Inverse.copy C _) ⟨Picker.select_safe L d f A w h p,
    C.repr (p:=selectCode (b:=p) d E O)
      (Twin.Proofs.WLMI.Normalize.selectCode C.link d E E f.gauss O O f.routine) (A,w)⟩

def fee (C : Machine K) (F : MM.Square) (r : ℕ) :=
  max (Inverse.price C (a:=2) (d:=1) F (r+r) 0) (Product.fee C F.rule r 0)

theorem method (L : Laws C) (F : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    (A : Mat K r n) (w : Wt n) (h : UnitColumns A) :
    C.safe (fee C F r) (tree (Layer.method (K:=K) F hr hn).code.program)
      ((Picker.matrixWeight C n r).repr (A,w)) := by
  let d : Fin n := ⟨0,hr.trans_le hn⟩
  have h₁ : r ≤ r+r := by omega
  have h₂ : 0 < r+r := by omega
  let E := Gauss.fast (K:=K) (a:=2) (d:=1) F (by decide) h₂ h₁ le_rfl
  let R := Gauss.fast (K:=K) (a:=2) (d:=1) F (by decide) h₂ h₁ h₁
  let S := Gauss.scheme (K:=K) (a:=2) (d:=1) F (by decide) (2*(r+r))
  let R' : Scheme K (2*r) (Gauss.stretch (a:=2) (d:=1) F (2*(r+r))) :=
    ⟨fun m hm hu => S.products m hm (by omega)⟩
  let P := Fast.wide R' hr hn
  have hp : r+r ≤ 2^(LV.logR r) := by
    rw [← two_mul]; exact Nat.le_pow_clog (by decide) _
  let O := Reduce.Sort.order (K:=K) d (LV.logR r) h₂ hp
  have f : Picker.Format C E O (fee C F r) 0 := by
    refine ⟨?_,Nat.zero_le _,Twin.Proofs.WLMI.Gauss.fast C.link (a:=2) (d:=1) F
      (by decide) h₂ h₁ le_rfl,Twin.Proofs.WLMI.Reduce.Sort.order C.link d
        (LV.logR r) h₂ hp,Picker.sorting d _ h₂ hp⟩
    intro B hx
    exact (Inverse.run_fast C (a:=2) (d:=1) F (by decide) h₂ h₁ le_rfl (X:=B) hx).mono
      (le_max_left ..)
  have hf : Picker.Works C R (fee C F r) 0 := by
    intro B hx
    exact (Inverse.run_fast C (a:=2) (d:=1) F (by decide) h₂ h₁ h₁ (X:=B) hx).mono
      (le_max_left ..)
  have hw (X : Sq K r) (Y : Mat K r n) (hy : Table C.g Y 0) :
      Product.Charged C (fee C F r) P X Y := by
    apply C.mono _ (le_max_right (Inverse.price C (a:=2) (d:=1) F (r+r) 0) (Product.fee C F.rule r 0))
    unfold P Fast.wide
    generalize MM.chunks hr hn = hch
    cases hch
    exact Product.chunks C (R'.products r hr (by omega)) hr hn
      (fun _ _ => Product.scheme C (a:=2) (d:=1) F (by decide) (2*(r+r)) hr (by omega)) (.inr hy)
  unfold Layer.method Normalize.build
  obtain ⟨hc,hb⟩ := MM.chunks hr hn
  exact run L R P d E O f hf hw A w (h.table C.g 0) (n/r+1)

end WLMI.ThreadBits.Digits.Normal
