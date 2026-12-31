import Rank2.Large.Order
import Rank2.Large.Dual

/-! Build the initial profile and use both types of large target on one fixed pair of endpoint matrices. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Numbered I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace Survey
open Flow

def stamp (v : Assemble.Result (r^8) (Line m)) :
    Flow (Mat I (Line m)) (Mat I (Line m)) (Named m r) :=
  (tag (c := v.c) v.thin).map (fun M => ⟨v,M⟩)

omit [DecidableEq K] [DecidableEq I] [Online.Address I] [Online.Numbered I] in
theorem stamp_data {v : Assemble.Result (r^8) (Line m)}
    (hv : v.Valid (cols L) (coords S))
    {M : Trial.Label m (Fin (v.c+1))} (hM : Covers (c := v.c) v.thin M) :
    Named.Valid (r := r) ⟨v,M⟩ L S := ⟨hv,hM⟩

omit [DecidableEq I] [Online.Address I] [Online.Numbered I] in
theorem stamp_ok {v : Assemble.Result (r^8) (Line m)}
    (hv : v.Valid (cols L) (coords S))
    (g : Gauge K) (hr : 1 ≤ r) (hm : m ≤ r^3200) :
    ∃ a : Named m r, a.Valid L S ∧ Holds (stamp v) (height g) L L a (85*r^3216) 0 := by
  obtain ⟨M,hM,h₂⟩ := tag_ok (c := v.c) v.thin g (E := Mat I (Line m)) L
  have ha := stamp_data hv hM
  exact ⟨_,ha,(h₂.map (fun M => (⟨v,M⟩ : Named m r))).weaken
    (Budget.tag ha.fits hr hm) le_rfl⟩

def collect (u : Resources d m r G R Z) (hi : Fintype.card I ≤ 4*width m)
    (S : Finset (Fin m)) : Flow (Mat I (Line m)) (Mat I (Line m)) (Named m r) :=
  (Assemble.program (u.colours hi) (r^8) (coords S)).bind stamp

theorem budget {r : ℕ} (hr : 2000 ≤ r) :
    (r^8)^1096 + 85*r^3216 ≤ 17*r^8768 := by
  have h : (r^8)^1096 ≤ 1*r^8768 := by
    rw [one_mul,← pow_mul]
  have hh : 85*r^3216 ≤ 16*r^8768 := by
    have hx : Mono r (85*r^3216) 85 3216 := le_rfl
    have hv := (Mono.one (hx.shift (by omega))).widen (by omega : 1 ≤ r)
      (by decide : 3216+1 ≤ 8768)
    exact le_trans hv (Nat.mul_le_mul_right _ (by decide : 1 ≤ 16))
  exact (Mono.one (by simpa using h : (r^8)^1096 ≤ r^8768)).add (show Mono r (85*r^3216) 16 8768 from hh)


omit [Online.Numbered I] in
theorem collect_ok (u : Resources d m r G R Z) (hi : Fintype.card I ≤ 4*width m)
    (hl : Small g b L) (S : Finset (Fin m)) :
    ∃ a : Named m r, a.Valid L S ∧ Holds (collect u hi S) (height g) L L a
      (17*r^8768) (Assemble.peak (r^8) G b) := by
  obtain ⟨v,hv,h₁⟩ := Assemble.program_spec (u.colours_ok hi) hl (coords S)
  obtain ⟨a,ha,h₂⟩ := stamp_ok hv g u.core.one u.core.size
  exact ⟨a,ha,(h₁.bind (f := stamp) h₂).weaken (budget u.core.large) (Nat.max_zero _).le⟩

def guard (u : Resources d m r G R Z) (hi : Fintype.card I ≤ 4*width m)
    (hj : Fintype.card J ≤ 4*width m) (a : Named m r) :
    Flow (Dual.Input d m I J) (Point m) Bool :=
  Flow.test (.le (.number (a.data.key+1)) (.number ((r^8)^2)))
    (if h : a.Fit then Dual.run u a hi hj h else .exec (.seq .snd .fst) false)
    (.exec (.seq .snd .fst) false)

def locate (d m : ℕ) (I J : Type) : Code (Dual.Input d m I J) (Mat I (Line m)) :=
  .seq .snd (.seq .snd .fst)

def run (u : Resources d m r G R Z) (hi : Fintype.card I ≤ 4*width m)
    (hj : Fintype.card J ≤ 4*width m) (S : Finset (Fin m)) :
    Flow (Dual.Input d m I J) (Point m) Bool :=
  ((collect u hi S).pre (locate d m I J)).keep.bind fun a =>
    (guard u hi hj a).pre .fst

def peak (G : ℕ) (R Z : ℕ[X]) (d m r b : ℕ) :=
  Assemble.peak (r^8) G b + Dual.peak G R Z d m r b

theorem run_ok (u : Resources d m r G R Z) (S : Finset (Fin m)) (hd : D.Small g b)
    (ht : Stage.Bounded g h t) (hz : Stage.Alphabet g h z)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (hb : 2 ≤ b) (hh : h ≤ b) :
    ∃ t' f, ∃ (a : Named m r) (E : Matrix a.F I K), a.Valid D.L S ∧
      E * pick D.L a.F = 1 ∧ Stage.Bounded g h t' ∧ Dual.Verdict D a E S t t' f ∧
      Holds (run u hi hj S) (height g) (z,t,D.data) t' f (23500*r^8768)
        (peak G R Z d m r b) := by
  obtain ⟨a,ha,hw⟩ := collect_ok u hi hd.1 S
  obtain ⟨t',f,E,he,ht',hv,hv'⟩ := Dual.run_ok u ha hd ht hz hi hj hb hh
  let ξ : Dual.Input d m I J K := (z,t,D.data)
  have he₀ : Meets ((locate d m I J).run (height g) ξ) D.L 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have he₁ : Meets ((Code.fst : Code (Both (Dual.Input d m I J) (Mat I (Line m))) _).run
      (height g) (ξ,D.L)) ξ 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hn := (Tests.num (a.data.key+1) ((r^8)^2) (height g) (A := Dual.Input d m I J) ξ).yes
    (show a.data.key+1 ≤ (r^8)^2 from ha.fits)
  have hg : Holds (guard u hi hj a) (height g) ξ t' f (4+23480*r^8768)
      (max 0 (Dual.peak G R Z d m r b)) := by
    unfold guard
    simp only [dite_eq_left ha.fits]
    exact test_yes hn hv'
  refine ⟨t',f,a,E,ha,he,ht',hv,?_⟩
  have hc := ((hw.pre he₀).keep).bind (f := fun a => (guard u hi hj a).pre .fst)
    (hg.pre he₁)
  have hu : 2000 ≤ r^8768 := u.core.large.trans (Nat.le_self_pow (by decide) _)
  exact hc.weaken (by omega) (by unfold peak; omega)

end Survey
end Rank2.Large.Batch
