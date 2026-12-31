import Rank2.Assembly.Encode

/-! Numerical rank at one point of the compressed pencil. Only the
right-hand columns move, and their total assembly cost is quadratic. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Assembly
open Matrix Run Pencil Compress

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}
open Code Elim

abbrev Query (m : ℕ) := Both (Instance m) (Both (Mask m) (Point m))
abbrev Measure (m : ℕ) := Code (Query m) Index

def maskedValue (l : Fin m) : Code (Query m) Scalar :=
  .cond (atIdx (.seq .snd .fst) l) (atIdx (.seq .snd .snd) l) (.lit false)

def item (i j : Fin (side m)) : Code (Query m) Scalar :=
  let b := get (.seq .fst .fst) i j
  match box m j with
  | .inl _ => b
  | .inr q => .add b (.mul (get (atIdx (.seq .fst (.seq .snd .fst)) q.1) i q.2)
      (maskedValue q.1))

theorem at_cell (B : Basic m K) (s : Support m) (t : Fin m → K) (i j : Fin (side m)) :
    let a := instanceOf B
    atPoint a s t i j = match box m j with
      | .inl _ => a.1 i j
      | .inr q => a.1 i j + a.2.1 q.1 i q.2 * masked s t q.1 := by
  dsimp only
  rw [at_eq, ← Grid.ordinary, Matrix.submatrix_apply]
  simp only [Grid.hom,of_apply,instanceOf,constant,cols]
  cases box m j <;> cases box m i <;> simp [Matrix.one_apply]

variable [DecidableEq K]

theorem masked_ok {a : Instance m K} {t : Fin m → K} (ht : Stage.Bounded g h t)
    (l : Fin m) (s : Support m) :
    Meets ((maskedValue l).run (height g) (a,s,t)) (masked s t l) 5 2 ∧
      height g (masked s t l) ≤ h+2 := by
  have hz := height_zero g
  have hl := ht l
  cases he : s l <;> simp [maskedValue,atIdx,Code.run,Run.step,Run.pure,Run.bind,masked,he] <;>
    unfold Meets <;> simp <;> omega

omit [DecidableEq K] in
theorem height_mul {x y : K} {b c : ℕ} (hx : height g x ≤ b) (hy : height g y ≤ c) :
    height g (x*y) ≤ b+c+2 := by
  obtain ⟨d,hd⟩ := Fits.of_height hx
  obtain ⟨e,he⟩ := Fits.of_height hy
  exact (hd.mul he).height_le

theorem item_ok {t : Fin m → K} (ha : InputBound g b (instanceOf B)) (ht : Stage.Bounded g h t)
    (i j : Fin (side m)) :
    let a := instanceOf B
    Meets ((item i j).run (height g) (a,s,t)) (atPoint a s t i j) 17 (2*b+h+7) ∧
      height g (atPoint a s t i j) ≤ 2*b+h+7 := by
  let a := instanceOf B
  have hb : height g (a.1 i j) ≤ b := ha.1 i j
  have hc : Meets ((get (.seq .fst .fst) i j : Code (Query m) _).run (height g) (a,s,t))
      (a.1 i j) 4 0 := ⟨rfl,le_rfl,le_rfl⟩
  dsimp only
  rw [at_cell,item]
  cases eq : box m j with
  | inl l => exact ⟨hc.weaken (by decide) (Nat.zero_le _),hb.trans (by omega)⟩
  | inr q =>
    have hu : height g (a.2.1 q.1 i q.2) ≤ b := ha.2.1 i q
    have he : Meets ((get (atIdx (.seq .fst (.seq .snd .fst)) q.1) i q.2 :
        Code (Query m) _).run (height g) (a,s,t)) (a.2.1 q.1 i q.2) 6 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    obtain ⟨hv,hz⟩ := masked_ok (a := a) ht q.1 s
    have hp := height_mul hu hz
    have hprod := op_meets .mul he hv (Nat.zero_le _) (show 2 ≤ b+(h+2)+2 by omega) hp
    have hsum := height_add hb hp
    have hs := op_meets .add hc hprod (Nat.zero_le _) (show b+(h+2)+2 ≤ b+(b+(h+2)+2)+3 by omega)
      hsum
    exact ⟨hs.weaken le_rfl (by omega),hsum.trans (by omega)⟩

def score (f : Solve (Fin (side m)) (Fin (side m))) : Measure m :=
  .seq (matrix item) (.seq f .fst)

def scoreW (m w : ℕ) := matCost (side m) (side m) 17 + w
def scoreH (m G b h : ℕ) :=
  (2*b+h+7) + limit (4*(4*width m)) (2*b+h+7) (G*(4*(4*width m)))

theorem score_ok {t : Fin m → K} {f : Solve (Fin (side m)) (Fin (side m))}
    (hf : Gauss f w (4*(4*width m)) (G*(4*(4*width m))))
    (ha : InputBound g b (instanceOf B)) (ht : Stage.Bounded g h t) (s : Support m) :
    Meets ((score f).run (height g) (instanceOf B,s,t)) (numeric (instanceOf B) s t)
      (scoreW m w) (scoreH m G b h) := by
  have he := Code.tab_meets (fun i => Code.tab_meets (fun j => (item_ok (s := s) ha ht i j).1))
  rw [Fintype.card_fin] at he
  obtain ⟨r,P,hr,hP⟩ := hf K g _ (atPoint (instanceOf B) s t)
    (fun i j => (item_ok (s := s) ha ht i j).2)
  have hp : Meets ((Code.fst : Code (Answer (Fin (side m)) (Fin (side m))) _).run
      (height g) (r,P)) (numeric (instanceOf B) s t) 0 0 :=
    ⟨hP.rank.symm,le_rfl,le_rfl⟩
  exact (seq_meets he (seq_meets hr hp)).weaken (by simp [scoreW,matCost])
    (by unfold scoreH; omega)

end Rank2.Assembly
