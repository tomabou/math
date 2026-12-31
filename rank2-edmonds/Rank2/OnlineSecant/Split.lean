import Rank2.OnlineSecant.Frame

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

variable {v₀ : Frame m}
structure Halves (m : ℕ) where
  lo : Support m
  hi : Support m
  road : UniformForest.Road m

structure Sections (s : Halves m) (G : Node m I) : Prop where
  lo : s.lo = G.lower
  hi : s.hi = G.upper
  road : s.road.Fits G.lower

open OnlinePile (stain stain_ok cut cut_ok extent extent_ok)

def castMask (l : List (Fin m)) : Run (Support m) :=
  let q := clear m false
  let t := stain q.val l
  .step t.val.1.get (q.work+t.work+8)

theorem cast_ok (l : List (Fin m)) :
    (castMask l).val = subsetMask l.toFinset ∧
    (castMask l).work = 6*m+6+(24*l.length+16)+8 := by
  have ht := stain_ok (clear m false).val l
  unfold castMask
  constructor
  · funext j
    apply Bool.eq_iff_iff.mpr
    simp only [Run.step,ht.1,get_clear,Bool.false_eq_true,false_or,subsetMask,
      decide_eq_true_eq,List.mem_toFinset]
  · dsimp only [Run.step];rw [ht.2.2];rfl

def bisectFrame (v : Frame m) : Run (Halves m) :=
  let r := OnlinePile.extent v.lines
  let d := cut (r.val/2) v.lines
  let l := castMask d.val.1
  let u := castMask d.val.2
  let p := describe l.val
  .step ⟨l.val,u.val,p.val⟩ (r.work+d.work+l.work+u.work+p.work+48)

variable [Address I] [Fintype I]

theorem bisected (h : Valid v₀ σ G) :
    Post (bisectFrame v₀) (256*m+512) 0 (fun s => Sections s G) := by
  let j := (OnlinePile.extent v₀.lines).val/2
  let d := cut j v₀.lines
  have hd : d.val = _ := (cut_ok j v₀.lines).1
  have hw : d.work ≤ _ := (cut_ok j v₀.lines).2
  have he : (castMask d.val.1).val = G.lower ∧ (castMask d.val.2).val = G.upper := by
    rw [(cast_ok _).1,(cast_ok _).1,hd]
    unfold j
    rw [(extent_ok _).1,h.length,h.lines];exact ⟨rfl,rfl⟩
  have hr := described (castMask d.val.1).val
  refine ⟨⟨he.1,he.2,?_⟩,?_,le_rfl⟩
  · rw [←he.1];exact hr.val
  · change (OnlinePile.extent v₀.lines).work+d.work+(castMask d.val.1).work+(castMask d.val.2).work+
      (describe (castMask d.val.1).val).work+48 ≤ _
    rw [(extent_ok _).2,(cast_ok _).2,(cast_ok _).2]
    have hh : d.val.1.length + d.val.2.length = v₀.lines.length := by
      rw [hd];simp;omega
    have := h.axes
    have := hr.work
    omega

end Rank2.OnlineSecant

