import Rank2.OnlineSecant.UpBridge
import Rank2.OnlineSecant.DownRun
import Rank2.OnlineSecant.Lowest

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

@[noinline,nospecialize] def downPass (hd : 15 ≤ d) (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s : ℕ) (A : Wire) (I : Type)
    (F : Guard (Fintype I)) (L : Guard (Address I))
    (G : Guard (Node m I)) (σ : Guard (I ↪ Fin m)) (x : Frame m)
    (h : @Valid m I L.spec F.spec x σ.spec G.spec)
    (Z : Guard (Code A (Point d)))
    (Q R : Guard (Desk A m (Channel p) Unit (count (@Node.area m I F.spec G.spec))))
    (t : ℕ) (z : EC Z.spec c t) (a : Station Q.spec c t) (b : Station R.spec c t)
    (D : Halves m) (hd₀ : Sections D G.spec) (hb : Budget c t s (n+1) N) :
    letI := F.spec
    letI := L.spec
    FF' (Secant.descend g.spec Z.spec G.spec y Q.spec R.spec) (project σ.spec) (c+1)
      (1900000*m+20000+6*t) := by
  letI := F.spec
  letI := L.spec
  have h₁ : 8 ≤ t := by have := hb.low;omega
  have h₂ : 5000+2*t ≤ c := by have := hb.base;omega
  exact ⟨downRun hd g f y s A I F L G σ x h Z Q R t z a b D hd₀ hb,
    (descendFF f z y a b h hd₀ h₁ h₂).ok,(descendFF f z y a b h hd₀ h₁ h₂).same⟩

open scoped Classical in
@[macro_inline] def nextLayer (hd : 15 ≤ d)
    (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s : ℕ) (n : ℕ) (ih : Hidden hd g.spec y s n c N) :
    Hidden hd g.spec y s (n+1) c N := by
  intro A I F L
  letI := F.spec
  letI := L.spec
  dsimp only [AtShape]
  intro G σ x h Z Q R t z a b hb
  have hs := hb.stages
  have hm : c+1 ≤ N := by omega
  rw [Secant.solve]
  dsimp only [Secant.recurse]
  refine FF'.pad (FF'.charge (Run.step () 1) (b:=1) ⟨le_rfl,rfl⟩ (a:=t+1) ?_) (by omega)
  refine FF'.byTag _ h.empty (fun hi => idleFF (a.center.mono (by omega) le_rfl) hi) ?_
  intro _
  let d₀ := bisectFrame x
  have hd₀ := bisected h
  refine FF'.pad (allot (c:=N) (a:=3200000*m+50000+12*t) ?_ le_rfl ?_) (by omega)
  · have p := downPass hd g f y s A I F L G σ x h Z Q R t z a b d₀.val hd₀.val hb
    exact FF'.pad (FF'.charge d₀ ⟨hd₀.work,rfl⟩
      ((p.mono hm le_rfl).bind (b':=1200000*m+25000+6*t)
        (fun e => upPass hd g f y s A I F L G σ x h Z Q R t z a b d₀.val hd₀.val hb ih e)))
      (by omega)
  · rw [Nat.mul_succ]
    have := Nat.mul_le_mul_right m (show 3200000 ≤ N by omega)
    omega

end Rank2.OnlineSecant

