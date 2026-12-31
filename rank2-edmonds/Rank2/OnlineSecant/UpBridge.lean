import Rank2.OnlineSecant.UpRun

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

@[noinline,nospecialize] def upPass (hd : 15 ≤ d) (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s : ℕ) (A : Wire) (I : Type)
    (F : Guard (Fintype I)) (L : Guard (Address I))
    (G : Guard (Node m I)) (σ : Guard (I ↪ Fin m)) (x : Frame m)
    (h : @Valid m I L.spec F.spec x σ.spec G.spec)
    (Z : Guard (Code A (Point d)))
    (Q R : Guard (Desk A m (Channel p) Unit (count (@Node.area m I F.spec G.spec))))
    (t : ℕ) (z : EC Z.spec c t) (a : Station Q.spec c t) (b : Station R.spec c t)
    (D : Halves m) (hd₀ : Sections D G.spec) (hb : Budget c t s (n+1) N)
    (ih : Hidden hd g.spec y s n c N) (e : Support m) :
    letI := F.spec
    letI := L.spec
    let F := project σ.spec e
    let z' := Secant.carry G.spec (Channel p) Z.spec
    let p₀ := original G.spec Q.spec
    let k := near G.spec Q.spec
    let j := far G.spec R.spec
    let left := Secant.solve hd g.spec Unit y s n (Down A G.spec (Channel p)) _ (G.spec.left F) z'
      (p₀.narrow (G.spec.left_in F)) (k.narrow (G.spec.left_in F))
    let right := Secant.solve hd g.spec Unit y s n (Down A G.spec (Channel p)) _ (G.spec.right F) z'
      (k.narrow (G.spec.right_in F)) (j.narrow (G.spec.right_in F))
    FF' (Secant.rise g.spec z' G.spec y p₀ F left right) (signals σ.spec) N
      (1200000*m+25000+6*t) := by
  letI := F.spec
  letI := L.spec
  exact ⟨upRun hd g f y s A I F L G σ x h Z Q R t z a b D hd₀ hb ih e,
    (children f (reveal ih) z a b h hd₀ hb e).ok,
    (children f (reveal ih) z a b h hd₀ hb e).same⟩

end Rank2.OnlineSecant

