import Rank2.OnlineLocal.Sum
import Rank2.Forest.Projected
import Rank2.Forest.ProjectionSpeed

/-! The final dense test matrix, in quadratic projectWork. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Station
open Code Run Internal Forecast

abbrev ProjectData (m p : ℕ) := Both (Chart m p) (Mat (Line m) Unit)

def multiply (m p : ℕ) : Code (Chart m p) (Mat (Line m) Unit) :=
  .matrix fun i j => .fixedSum fun k : Fin p =>
    .mul (.get (.seq .snd .fst) i k) (.get (.seq .snd (.seq .snd .snd)) k j)

def core (m p : ℕ) : Bank (ProjectData m p) (Line m) (Line m) := Code.get (.seq .fst .fst)

def image (m p : ℕ) : Bank (ProjectData m p) (Line m) Unit := Code.get .snd

def project {m p : ℕ} (Y : Memory m p) : Project m p :=
  .keep (multiply m p)
    (.keep (Forecast.create Y.cover.parent (core m p) (image m p))
      (Forecast.dense (ProjectData m p) Y.cover))

def multiplyW (m p : ℕ) := matCost (m*2) 1 (p*10+1)
def multiplyH (p h : ℕ) := p*(h+h+2+3)+2
def projectWork (m p : ℕ) := multiplyW m p + (Forecast.cost m 4 + matCost (m*2) (m*2) 14)
def projectPeak (m p h : ℕ) := 4*Forecast.high m (multiplyH p h+h)+7

theorem projectWork_bound (m p : ℕ) (hp : p ≤ 4*width m) : projectWork m p ≤ 1000*width m^2 := by
  have hn : levels m ≤ width m+1 := Nat.add_le_add_right (Nat.log_le_self ..) _
  have he (m p : ℕ) :=
    show projectWork m p = m*2*(p*10+5)+ (3*m + (4+m*109+levels m*(m*13)+24*m) +
      m*2*(m*2*16+2)) by
        unfold projectWork multiplyW matCost Forecast.cost PredictionCode.tableWork
          PredictionCode.rowWork
        ring
  rw [he]
  have ha := Nat.mul_le_mul_left m hp
  have hb := Nat.mul_le_mul_right m hn
  unfold width at *
  nlinarith

open Polynomial in
theorem projectPeak_bound : ∃ P : ℕ[X], ∀ m p h, projectPeak m p h ≤ P.eval (h+m+p) := by
  let size := fun i : ℕ × ℕ × ℕ => i.2.2+i.1+i.2.1
  have hm : Poly size (fun i => i.1) := Poly.basic fun _ => by unfold size; omega
  have hp : Poly size (fun i => i.2.1) := Poly.basic fun _ => by unfold size; omega
  have hh : Poly size (fun i => i.2.2) := Poly.basic fun _ => by unfold size; omega
  have hv := (((hp.mul (((hh.add hh).add (Poly.const _ 2)).add
    (Poly.const _ 3))).add (Poly.const _ 2)).add hh)
  have ha := (((Poly.const size 2).mul ((Poly.const _ 1).add hm)).mul
    (((Poly.const _ 20).mul hv).add (Poly.const _ 51))).add hv
  obtain ⟨P,hP⟩ := ((Poly.const size 4).mul (ha.add (Poly.const _ 7))).add (Poly.const _ 7)
  exact ⟨P,fun m p h => hP (m,p,h)⟩

variable {m p h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {C : Mid m K} {R : EntryTable m p K} {x : Fin m → K} {v : Probe p K}
    {Y : Memory m p}

theorem multiply_ok (hR : Small g h R) (hv : Small g h v) (C : Mid m K) (x : Fin m → K) :
    Cost g (multiply m p) (C,R,x,v) (R*v) (multiplyW m p) (multiplyH p h) := by
  have hr := Delivers.read (A := Chart m p) (p := .seq .snd .fst) (w := 0) (x := (C,R,x,v))
    ⟨rfl,le_rfl,Nat.zero_le _⟩ hR
  have hu := Delivers.read (A := Chart m p) (p := .seq .snd (.seq .snd .snd)) (w := 0)
    (x := (C,R,x,v)) ⟨rfl,le_rfl,Nat.zero_le _⟩ hv
  have he : Delivers g (fun i j => .fixedSum fun k : Fin p =>
      .mul (.get (.seq .snd .fst) i k) (.get (.seq .snd (.seq .snd .snd)) k j))
      ((C,R,x,v) : Chart m p K) (R*v)
      (Fintype.card (Fin p)*(4+(4+1)+1)+1) (Fintype.card (Fin p)*(h+h+2+3)+2) := by
    intro i j
    rw [Matrix.mul_apply]
    exact Gives.fixedSum fun k => (hr i k).mul (hu k j)
  rw [Fintype.card_fin] at he
  have ht := he.pack
  simp only [Line,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin] at ht
  exact ⟨ht,he.small⟩

theorem project_ok (hC : Small g h C) (hR : Small g h R) (hv : Small g h v)
    (hf : Fixed Y C R v) (x : Fin m → K) :
    Cost g (project Y) (C,R,x,v) (Y.forest.Q C (R*v)) (projectWork m p) (projectPeak m p h) := by
  have he := multiply_ok hR hv C x
  let a : ProjectData m p K := ((C,R,x,v),R*v)
  have hc : Delivers g (core m p) a C 4 (multiplyH p h+h) :=
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (hC.mono (Nat.le_add_left ..))
  have hr : Delivers g (image m p) a (R*v) 4 (multiplyH p h+h) :=
    Delivers.saved (he.low.mono (Nat.le_add_right ..)) _
  have ht := created Y.cover.parent hc hr (by decide)
  have hh : 2 ≤ Forecast.high m (multiplyH p h+h) := by unfold Forecast.high; omega
  have hz := dense_ok hf.valid ht.low hh a
  exact (he.keep (ht.keep hz)).weaken le_rfl (by unfold projectPeak Forecast.high; omega)

theorem projectionSpeed : ProjectionSpeed := by
  obtain ⟨P,hP⟩ := projectPeak_bound
  refine ⟨1000,P,fun m p hp Y => ⟨project Y,?_⟩⟩
  intro K _ _ g h C R x v hC hR hv hf
  have he := (project_ok hC hR hv hf x).weaken (projectWork_bound m p hp) (hP m p h)
  exact ⟨he.run,he.low⟩

end Rank2.Forest.Station
