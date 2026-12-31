import Rank2.OnlinePile.Scan

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}

open UniformForest (get_clear clear)
open Circuit.Job

theorem view_cons (j : Item A m p c b) (l : Jobs A m p c b) :
    Jobs.view (j::l) = j.source.spec :: Jobs.view l := rfl

theorem scan_ok (v : Vector Bool m) (l : Jobs A m p c b) :
    (∀ i, (scan v l).val.marks.get i = true ↔
      v.get i = true ∨ footprint (Jobs.view l) i = true) ∧
    (scan v l).val.size = volume (Jobs.view l) ∧
    (scan v l).val.rules = tests (Jobs.view l) ∧
    (scan v l).work ≤ 128*volume (Jobs.view l)+16 := by
  induction l generalizing v with
  | nil => simp [Jobs.view,scan,Run.step,blank]
  | cons j l ih =>
    let a := stain v j.payload.sites
    obtain ⟨hv,hn,hr,hw⟩ := ih a.val.1
    obtain ⟨hp,hc,ht⟩ := stain_ok v j.payload.sites
    have hv' : ∀ i, (scan a.val.1 l).val.marks.get i = true ↔
        v.get i = true ∨ footprint (Jobs.view (j::l)) i = true := by
      intro i
      rw [hv,hp,j.payload.listed,view_cons,footprint_cons,joint,Bool.or_eq_true,or_assoc]
    refine ⟨hv',?_,?_,?_⟩
    · simp only [scan,Run.step,view_cons,volume_cons,hc,site_count,(weigh_ok _).1,
        j.payload.valid];rw [hn]
    · exact (paste_ok _ _).1.trans (by rw [j.payload.valid,hr,view_cons,tests_cons])
    have he := weigh_ok j.payload.rules
    have hs := site_count j.payload
    simp only [scan,Run.step,view_cons,volume_cons,ht,(paste_ok _ _).2]
    rw [← j.payload.valid]
    unfold a at hw
    omega

structure Summary (l : List (Work A m p)) (q : Total m p) : Prop where
  active : q.active = footprint l
  volume_eq : q.size = volume l
  tests_eq : q.rules = tests l

def summarize (l : Jobs A m p c b) : Run (Total m p) :=
  let z := clear m false
  let w := scan z.val l
  .step w.val (z.work+w.work+16)

theorem summary (l : Jobs A m p c b) :
    Summary (Jobs.view l) (summarize l).val ∧
    (summarize l).work ≤ 128*(m+volume (Jobs.view l)+1) := by
  obtain ⟨h,hv,ht,hw⟩ := scan_ok (clear m false).val l
  refine ⟨⟨?_,hv,ht⟩,?_⟩
  · funext i
    apply Bool.eq_iff_iff.mpr
    exact (h i).trans (by rw [get_clear];simp)
  · change 6*m+6+(scan _ l).work+16 ≤ _
    omega

end Rank2.OnlinePile

