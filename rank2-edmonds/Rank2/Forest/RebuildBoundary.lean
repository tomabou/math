import Rank2.Forest.RebuildInput

/-! Closing an interval or starting from an arbitrary compatible
forest. The journal may be empty on the first call. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Rebuild
open Run Circuit Internal Code Polynomial

variable {m p d h c t : ℕ} {K : Type} [Field K] [DecidableEq K]
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {a : Fin m → K} {z : Fin d → K} {g : Gauge K}
    {Y : Memory m p} {J : Journal Y} {G : Kit d m} {P Q : ℕ[X]}

def boundary (G : Kit d m) (J : Journal Y) :
    Flow (Input d m p) (fun _ : Berth m p => Expansion.Columns m p) :=
  .keep (prepare d m p)
    (full G J (dense d m p) (Code.get (.seq .fst (rawR d m p))))

def limit (m : ℕ) := 5*m+m*Nat.log 2 m

def boundaryW (m p t : ℕ) :=
  prepareW m p + ((price m p m + m*StripTest.cost p 4) +
    (wakeW m p p 4 t + Draft.shapeW m 4) +
    (m*Challenge.bill p 4 + price m p m + 4*limit m*(p*23)))

def boundaryH (P Q : ℕ[X]) (m p c h : ℕ) :=
  max (prepareH p h)
    (max (shapeH P Q m p c (prepareH p h)) (Draft.peak (prepareH p h)))

theorem price_mono (m p : ℕ) : Monotone (price m p) := by
  intro i j hij
  unfold price matCost
  gcongr

omit [DecidableEq K] in
theorem price_bound {f : ℕ} {B : Berth m p} {y : Expansion.Columns m p K}
    (hf : Closed J g c C R t 4 (price m p) B y f) :
    prepareW m p + f ≤ boundaryW m p t := by
  obtain ⟨_,k,⟨i,_,hi,hk⟩,hf⟩ := hf
  have hj : Fintype.card J.outer ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (Y.cover.bound.trans (Charge.count_le _))
  have hd : drop Y B.state ≤ limit m := (Nat.sub_le ..).trans Y.potential_le
  have ha := price_mono m p hi
  have hb := price_mono m p (Charge.count_le (StripTest.region J.test))
  have he := Nat.mul_le_mul_right (StripTest.cost p 4) hj
  have hn := Nat.mul_le_mul_right (p*23) (Nat.mul_le_mul_left 4 hd)
  unfold shapeW at hf
  unfold boundaryW
  omega

theorem boundary_ok (hg : Valid G t P Q) (hp : p ≤ 4*width m) (hh : (m+1)*(2*c+7) ≤ h)
    (hz : Stage.Alphabet g c z) (ha : Stage.Bounded g h a)
    (hc : Small g h C) (hr : Small g h R) (hv : Small g (Y.allowance c) v)
    (hu : Small g h u) (hy : Y.Compatible C R v) (hj : J.Valid C R v u) :
    Arrives g (boundary G J) (input z a C R v u) (Berth.Paid J g c C R)
      (boundaryW m p t) (boundaryH P Q m p c h) := by
  have hv' := hv.mono ((cap _ _).trans hh)
  have ht := dense_open hp hh hz ha hc hr hv' hu
  have hR : Delivers g (Code.get (.seq .fst (rawR d m p)))
      (context z a C R v u) R 4 (prepareH p h) :=
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ ht.right
  have hf := closed hg ht hy hv hj hR
  exact Flows.keep (prepared hr hv' hu)
    (hf.change fun _ _ _ hb => ⟨hb.1,price_bound hb⟩)

end Rank2.Forest.Rebuild
