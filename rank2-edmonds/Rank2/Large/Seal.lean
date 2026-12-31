import Rank2.Large.Contact

/-! Numerical construction of the three charts. The extra endpoint
conditions may have any dimensions up to the scheme size. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Contact
open Matrix Transfer Pencil Run Code Polynomial Scheme

variable {m M d n w H G b h r : ℕ} {P : ℕ[X]} {K I J : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] {L : Matrix I (Line m) K} {R : Matrix (Line m) J K}
  {S C D : Matrix (Line m) (Line m) K} {Q : Matrix J I K}
  {x y : Fin m → K} {g : Gauge K} {E : Wire} {u : E K}
  {k : Scheme n w H G} {l : Code E (Mat I (Line m))} {r' : Code E (Mat (Line m) J)}
  {c d' : Code E (Mat (Line m) (Line m))} {t : Code E (Point m)}

def build (k : Scheme n w H G) (l : Code E (Mat I (Line m))) (c d : Code E (Mat (Line m) (Line m)))
    (r : Code E (Mat (Line m) J)) (x : Code E (Point m)) :=
  let s := k.resolvent c (scalesOf x)
  let p := k.pinv (k.times (k.times l s) r)
  let v := plus c (k.times (k.times c s) c)
  let l' := plus l (k.times (k.times l s) c)
  let r' := plus r (k.times (k.times c s) r)
  let a := Scheme.minus v (k.times (k.times r' p) l')
  testCode d x v a

def prepWork (n w : ℕ) := 3*(n*3+2+49*w+2)

omit [DecidableEq K] [Online.Address I] [Online.Address J] in
theorem bounds (hb : 2 ≤ b) (hx : Stage.Bounded g b x)
    (hd : Small g b D) (ha : Small g b (advance C S))
    (hc : Small g b (inner C S L R Q)) :
    ∀ i, Merge.Bounded g b (tests x C D S L R Q i) := by
  intro i
  simp only [tests,three]
  split
  · exact ⟨fun _ => (height_zero _).trans hb,hd⟩
  · split
    · exact ⟨hx,ha⟩
    · exact ⟨hx,hc⟩

set_option maxHeartbeats 700000 in
theorem build_ok (hl : k.Done g b u l L 1) (hc : k.Done g b u c C 0)
    (hd : k.Done g b u d' D 0) (hr : k.Done g b u r' R 1)
    (ht : Meets (t.run (height g) u) x 2 0) (hx : Stage.Bounded g b x) (hb : 2 ≤ b)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n)
    (hm : Fintype.card (Line m) ≤ n) (hs : Resolves C (scales x) S)
    (hn : L*S*R ≠ 0) :
    ∃ A : Fin 3 → Merge.Base m 2 K, (∀ i, Merge.Bounded g (roof n H G b 49) (A i)) ∧
      (∀ y, (∀ i, Merge.Legal (A i) y) → Good L C D R y) ∧
      Meets ((build k l c d' r' t).run (height g) u) A (prepWork n w) (roof n H G b 49) := by
  have hS := resolvent_ok hc (scales_ok k ht hx hb hm) hm hs
  have hF := (hl.mul hS hi hm hm).mul hr hi hm hj
  obtain ⟨r,Q,hP,hp⟩ := hF.pivot hi hj
  have hcs := hc.mul hS hm hm hm
  have hv := hc.add (hcs.mul hc hm hm hm) hm hm
  have hL := hl.add ((hl.mul hS hi hm hm).mul hc hi hm hm) hi hm
  have hR := hr.add (hcs.mul hr hm hm hj) hm hj
  have ha := hv.sub ((hR.mul hP hm hj hi).mul hL hm hi hm) hm hm
  have hD := hd.atMost (k := 49) (by decide)
  have hv' := hv.atMost (k := 49) (by decide)
  have ha' := ha.atMost (k := 49) (by decide)
  have hh : b ≤ roof n H G b 49 := roof_mono n H G b (Nat.zero_le 49)
  have ht' := testCode_ok hD.expr.1 hv'.expr.1 ha'.expr.1 ht (hb.trans hh)
  rw [line_size] at hm
  refine ⟨tests x C D S L R Q, bounds (hb.trans hh) (hx.mono hh)
    hD.expr.2 hv'.expr.2 ha'.expr.2,fun _ => protected_point hs hn hp,?_⟩
  exact ht'.weaken (by unfold prepWork; omega) le_rfl

end Rank2.Large.Contact
