import Rank2.Large.BlockAction
import Rank2.Large.Scheme

/-! Building the small numerical pivot and the two local matrices,
with a fixed number of dense operations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Scheme
open Matrix Transfer Run Code

variable {I J T U K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype T] [Online.Address T] [Fintype U] [Online.Address U]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  {n w H G b j k : ℕ} {g : Gauge K} {W₀ : Wire} {x : W₀ K}
  {m : Scheme n w H G} {L : Matrix I T K} {R : Matrix T J K} {S C X : Matrix T T K}
  {W B : Finset T} {Y : Finset I} {Z : Finset J}
  {l : Code W₀ (Mat I T)} {c : Code W₀ (Mat T T)} {r : Code W₀ (Mat T J)}
  {d : Code W₀ (Mat W W)} {q : Code W₀ (Mat Z Y)}

def cut (A : Finset I) (B : Finset J) (p : Code W₀ (Mat I J)) :=
  p.seq (getRows ((↑) : A → I) ((↑) : B → J))

omit [Online.Address I] [Online.Address J] in
theorem Done.cut {p : Code W₀ (Mat I J)} {A : Matrix I J K}
    (hp : m.Done g b x p A j) (hi : Fintype.card Y ≤ n) (hj : Fintype.card Z ≤ n) :
    m.Done g b x (Scheme.cut Y Z p) (window Y Z A) (j+1) := by
  rw [window_eq]
  exact hp.take hi hj

def ident (T : Type) [Fintype T] [DecidableEq T] : Code W₀ (Mat T T) :=
  matrix fun i j => .lit (decide (i = j))

omit [Online.Address T] in
theorem ident_ok (m : Scheme n w H G) (g : Gauge K) (b : ℕ) (x : W₀ K)
    (h : Fintype.card T ≤ n) :
    m.Done g b x (ident T) (1 : Matrix T T K) 1 := by
  have hr : ∀ i j : T,
      Meets ((Code.lit (A := W₀) (decide (i = j))).run (height g) x)
        ((1 : Matrix T T K) i j) 1 2 := by
    intro i j
    by_cases he : i = j
    · subst j; simpa [Code.run,Meets,Run.step] using height_one g
    · simpa [Code.run,Meets,Run.step,he] using height_zero g
  have hs : Small g 2 (1 : Matrix T T K) := by
    intro i j
    rw [Matrix.one_apply]
    split
    · exact height_one g
    · exact height_zero g
  have hh : 2 ≤ roof n H G b 1 := by rw [roof,raiseH]; omega
  exact ⟨(matrix_meets hr).weaken (by rw [one_mul]; exact
    (Code.area m.pos h h (by decide)).trans m.area) hh,hs.mono hh⟩

theorem Done.inverse (hp : m.Done g b x c C k) (ht : Fintype.card T ≤ n) (hu : IsUnit C) :
    m.Done g b x (m.pinv c) C⁻¹ (k+1) := by
  obtain ⟨_,Q,hQ,hq⟩ := hp.pivot ht ht
  have hv := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have he := congrArg (fun A => C⁻¹*A*C⁻¹) hq.exact
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hv,Matrix.mul_one] at he
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hv,Matrix.one_mul] at he
  exact he ▸ hQ

def resolvent (m : Scheme n w H G) (c x : Code W₀ (Mat T T)) :=
  m.times x (m.pinv (Scheme.minus (ident T) (m.times c x)))

theorem resolvent_ok {u : Code W₀ (Mat T T)} (hc : m.Done g b x c C j)
    (hx : m.Done g b x u X k) (ht : Fintype.card T ≤ n) (hs : Resolves C X S) :
    m.Done g b x (m.resolvent c u) S (k+(1+(j+k+1)+1+1)+1) := by
  have hv := ((ident_ok m g b x ht).sub (hc.mul hx ht ht ht) ht ht).inverse ht hs.regular
  rw [← hs.res_eq]
  exact hx.mul hv ht ht ht

def localPivot (m : Scheme n w H G) (Y : Finset I) (Z : Finset J) (W : Finset T)
    (l : Code W₀ (Mat I T)) (r : Code W₀ (Mat T J)) (d : Code W₀ (Mat W W)) :=
  m.pinv (m.times (m.times (cut Y W l) d) (cut W Z r))

theorem pivot_ok (hl : m.Done g b x l L 0) (hr : m.Done g b x r R 0)
    (hd : m.Done g b x d (sectionM S W) j) (hw : Supported W S)
    (hi : Fintype.card Y ≤ n) (hj : Fintype.card Z ≤ n) (ht : Fintype.card W ≤ n) :
    ∃ k Q, m.Done g b x (m.localPivot Y Z W l r d) Q (j+5) ∧
      Elim.Pivot (window Y Z (L*S*R)) k Q := by
  have hh := ((hl.cut hi ht).mul hd hi ht ht).mul (hr.cut ht hj) hi ht hj
  rw [← window_transfer hw] at hh
  obtain ⟨k,Q,hq,hp⟩ := hh.pivot hi hj
  exact ⟨k,Q,hq.atMost (by omega),hp⟩

def localAdvance (m : Scheme n w H G) (B W : Finset T) (c : Code W₀ (Mat T T))
    (d : Code W₀ (Mat W W)) :=
  Scheme.plus (cut B B c) (m.times (m.times (cut B W c) d) (cut W B c))

theorem advance_ok (hc : m.Done g b x c C 0) (hd : m.Done g b x d (sectionM S W) 0)
    (hw : Supported W S) (hb : Fintype.card B ≤ n) (ht : Fintype.card W ≤ n) :
    m.Done g b x (m.localAdvance B W c d) (sectionM (advance C S) B) 6 := by
  change m.Done g b x _ (window B B (advance C S)) _
  rw [window_advance hw]
  exact (hc.cut hb hb).add (((hc.cut hb ht).mul hd hb ht ht).mul (hc.cut ht hb) hb ht hb) hb hb

def action (m : Scheme n w H G) (Y : Finset I) (Z : Finset J) (B W : Finset T)
    (l : Code W₀ (Mat I T)) (c : Code W₀ (Mat T T)) (r : Code W₀ (Mat T J))
    (d : Code W₀ (Mat W W)) (q : Code W₀ (Mat Z Y))
    (a : Code W₀ (Mat B U)) (h : Code W₀ (Mat W U)) (e : Code W₀ (Mat Y U)) :=
  let s := m.times (cut B W c) d
  let r' := Scheme.plus (cut B Z r) (m.times s (cut W Z r))
  let l' := Scheme.plus e (m.times (m.times (cut Y W l) d) h)
  Scheme.minus (Scheme.plus a (m.times s h)) (m.times (m.times r' q) l')

set_option maxHeartbeats 500000 in
theorem action_ok {Q : Matrix Z Y K} {A : Matrix T U K}
    {a : Code W₀ (Mat B U)} {h : Code W₀ (Mat W U)} {e : Code W₀ (Mat Y U)}
    (hl : m.Done g b x l L 0) (hc : m.Done g b x c C 0) (hr : m.Done g b x r R 0)
    (hd : m.Done g b x d (sectionM S W) 0) (hq : m.Done g b x q Q 0)
    (ha : m.Done g b x a (axes K B*C*A) j) (hh : m.Done g b x h (axes K W*C*A) j)
    (he : m.Done g b x e (axes K Y*L*A) j) (hw : Supported W S)
    (hi : Fintype.card Y ≤ n) (hj : Fintype.card Z ≤ n) (ht : Fintype.card W ≤ n)
    (hb : Fintype.card B ≤ n) (hu : Fintype.card U ≤ n) :
    m.Done g b x (m.action Y Z B W l c r d q a h e)
      (axes K B * inner C S L R (raise Y Z Q) * A) (4*j+17) := by
  rw [inner_action hw]
  have hs := (hc.cut hb ht).mul hd hb ht ht
  have rr := (hr.cut hb hj).add (hs.mul (hr.cut ht hj) hb ht hj) hb hj
  have ll := he.add (((hl.cut hi ht).mul hd hi ht ht).mul hh hi ht hu) hi hu
  have hr' := (rr.mul hq hb hj hi).mul ll hb hi hu
  exact ((ha.add (hs.mul hh hb ht hu) hb hu).sub hr' hb hu).atMost (by omega)

def localInner (m : Scheme n w H G) (Y : Finset I) (Z : Finset J) (B W : Finset T)
    (l : Code W₀ (Mat I T)) (c : Code W₀ (Mat T T)) (r : Code W₀ (Mat T J))
    (d : Code W₀ (Mat W W)) (q : Code W₀ (Mat Z Y)) :=
  m.action Y Z B W l c r d q (cut B B c) (cut W B c) (cut Y B l)

theorem inner_ok {Q : Matrix Z Y K} (hl : m.Done g b x l L 0)
    (hc : m.Done g b x c C 0) (hr : m.Done g b x r R 0)
    (hd : m.Done g b x d (sectionM S W) 0) (hq : m.Done g b x q Q 0)
    (hw : Supported W S) (hi : Fintype.card Y ≤ n) (hj : Fintype.card Z ≤ n)
    (ht : Fintype.card W ≤ n) (hb : Fintype.card B ≤ n) :
    m.Done g b x (m.localInner Y Z B W l c r d q)
      (sectionM (inner C S L R (raise Y Z Q)) B) 21 :=
  action_ok (A := (axes K B)ᵀ) hl hc hr hd hq (hc.cut hb hb) (hc.cut ht hb)
    (hl.cut hi hb) hw hi hj ht hb hb

end Rank2.Large.Scheme
