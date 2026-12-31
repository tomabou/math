import Rank2.OnlineSecant.Budget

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

variable [Address I] [Fintype I] {x : Frame m} {D : Halves m}
  {Q R : Desk A m (Channel p) Unit (count G.area)}

variable {hd : 15 ≤ d} {y : Channel p}

@[macro_inline] def invoke (p₀ : PlanAt hd E y s n c N) (h : Valid x σ G)
    (z : EC Z c t) (a : Station Q c t) (b : Station R c t) (hb : Budget c t s n N) :
    FF' (Secant.solve hd E Unit y s n A I G Z Q R) (signals σ) N (t+4) :=
  (Guard.call (P:=fun G => ∀ Q R : Guard (Desk A m (Channel p) Unit (count G.area)),
      Valid x σ G → Station Q.spec c t → Station R.spec c t →
      FF' (Secant.solve hd E Unit y s n A I G Z Q.spec R.spec) (signals σ) N (t+4))
    (fun g Q R h a b =>
      Guard.call (P:=fun σ => Valid x σ g.spec →
        FF' (Secant.solve hd E Unit y s n A I g.spec Z Q.spec R.spec) (signals σ) N (t+4))
        (fun u h =>
          (p₀ A I g u x h (Guard.wrap Z) Q R t
            (by rw [Guard.spec_wrap];exact z) a b hb).relabel
              (by rw [Guard.spec_wrap])) σ h)
    G (Guard.wrap Q) (Guard.wrap R) h
      (by rw [Guard.spec_wrap];exact a) (by rw [Guard.spec_wrap];exact b)).relabel
    (by rw [Guard.spec_wrap,Guard.spec_wrap])

@[macro_inline] def children (f : Runner E c)
    (ih : PlanAt hd E y s n c N) (z : EC Z c t) (a : Station Q c t) (b : Station R c t)
    (h : Valid x σ G) (hD : Sections D G) (hb : Budget c t s (n+1) N)
    (e : Support m) :
    let F := project σ e
    let z' := Secant.carry G (Channel p) Z
    let p₀ := original G Q
    let k := near G Q
    let j := far G R
    let left := Secant.solve hd E Unit y s n (Down A G (Channel p)) _ (G.left F) z'
      (p₀.narrow (G.left_in F)) (k.narrow (G.left_in F))
    let right := Secant.solve hd E Unit y s n (Down A G (Channel p)) _ (G.right F) z'
      (k.narrow (G.right_in F)) (j.narrow (G.right_in F))
    FF' (Secant.rise E z' G y p₀ F left right) (signals σ) N
      (1200000*m+25000+6*t) := by
  have hc := hb.base
  have hn := hb.stages
  have he : ∀ i, e (σ i) = project σ e i := fun i => rfl
  let L := narrowed x D.lo e
  let B := narrowed x D.hi (fun i => !(e i))
  have hl := left_ok h hD e he
  have hr := right_ok h hD e he
  let H := (Both (Point m) (Both (Mat (Line m) (Line (count G.area)))
    (Both (Mat (Line m) (Line (count G.area))) (Mat (Line (count G.area)) (Palette.East m (Channel p))))))
  let W := (Both (Both (Both A (Couple m)) H) H)
  have v := carried (G:=G) z p
  have p₀ := startAt a
  have k := centerAt a h (by omega)
  have j := lastAt b h (by omega)
  have h₁ := G.left_in (project σ e)
  have h₂ := G.right_in (project σ e)
  have l := invoke (A:=W) ih hl.val v (p₀.narrow hl.val.road h.road h₁)
    (k.narrow hl.val.road h.road h₁) hb.step
  have r := invoke (A:=W) ih hr.val v (k.narrow hr.val.road h.road h₂)
    (j.narrow hr.val.road h.road h₂) hb.step
  exact FF'.pad (FF'.charge L ⟨hl.work,rfl⟩ (FF'.charge B ⟨hr.work,rfl⟩
    (riseFF (A:=W) f v y p₀ h e he hl.val hr.val l r (by omega) (by omega)))) (by omega)

end Rank2.OnlineSecant

