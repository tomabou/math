import Rank2.OnlinePile.Weigh
import Rank2.OnlinePack.Fold
import Rank2.UniformForest.Travel
import Rank2.UniformForest.Sweep

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}

open UniformForest (get_write get_clear clear)
open Circuit.Job

def stain (v : Vector Bool m) : List (Fin m) → Run (Vector Bool m × ℕ)
  | [] => .step (v,0) 16
  | i::l =>
    let r := stain (v.set i.val true i.isLt) l
    .step (r.val.1,r.val.2+1) (r.work+24)

theorem stain_ok (v : Vector Bool m) (l : List (Fin m)) :
    (∀ j, (stain v l).val.1.get j = true ↔ v.get j = true ∨ j ∈ l) ∧
      (stain v l).val.2 = l.length ∧ (stain v l).work = 24*l.length+16 := by
  induction l generalizing v with
  | nil => simp [stain,Run.step]
  | cons i l ih =>
    have h := ih (v.set i.val true i.isLt)
    simp only [stain,Run.step,h.2.1,h.2.2,List.length_cons,true_and]
    refine ⟨fun j => ?_,by omega⟩
    rw [h.1,get_write,List.mem_cons]
    split <;> grind

theorem site_count {j : Work A m p} (t : Payload j c b) :
    t.sites.length = count j.sites := by
  have h : t.sites.toFinset = Finset.univ.filter (fun i => j.sites i) := by
    ext i
    simp [t.listed]
  rw [←List.toFinset_card_of_nodup t.once,h];rfl

variable {l : Jobs A m p c b}

theorem lengths (l : Jobs A m p c b) : l.length ≤ volume (Jobs.view l) := by
  simpa only [Jobs.view,List.length_map] using
    (show (Jobs.view l).length ≤ volume (Jobs.view l) by
      have := volume_bound (Jobs.view l);omega)

structure Total (m p : ℕ) where
  marks : Vector Bool m
  size : ℕ
  rules : Rules m p

def Total.active (t : Total m p) : Support m := t.marks.get

def paste {α : Type} (r : List α) : List α → Run (List α)
  | [] => .step r 8
  | i::l => let p := paste r l; .step (i::p.val) (p.work+8)

theorem paste_ok {α : Type} (r l : List α) :
    (paste r l).val = l ++ r ∧ (paste r l).work = 8*l.length+8 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih => simp only [paste,Run.step,ih.1,ih.2,List.length_cons,List.cons_append,true_and];omega

def scan (v : Vector Bool m) : Jobs A m p c b → Run (Total m p)
  | [] => .step ⟨v,0,[]⟩ 16
  | j::l =>
    let a := stain v j.payload.sites
    let u := weigh j.payload.rules
    let r := scan a.val.1 l
    let z := paste r.val.rules j.payload.rules
    .step ⟨r.val.marks,1+a.val.2+u.val+r.val.size,z.val⟩
      (a.work+u.work+r.work+z.work+48)

end Rank2.OnlinePile

