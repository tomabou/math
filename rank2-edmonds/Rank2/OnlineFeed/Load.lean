import Rank2.OnlineThin.Parse
import Rank2.Forest.FeederRun

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineFeed
open Online Online.Ordinal
open Forest Forest.Space Forest.Space.Builder Forest.Space.Feeder Elim Code Run Polynomial Meso.Delay Forest.Stripe
noncomputable section
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

section
variable {I J U K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype J] [Fintype U]
    {A : Wire} {g : Gauge K} {x : A K} {n w H s G h r b : ℕ}
    {Y : Matrix I J K} {M : Matrix U J K}
    {y : Bank A I J} {a : Bank A U J} {p : Builder I J U}
    {e : I → J} {q : Thin.Choice J}

variable [Address J] [Address U] [DecidableEq J]

def insert (p : Builder I J U) (e : I → J) (y : Bank A I J) (a : Bank A U J) :
    Flow A (Extended I J) :=
  .keep (first p e y a) ((OnlineThin.parse p.solve .snd).bind fun q =>
    .send q (build p q.2 y))

theorem inserted [DecidableEq I] (e : I → J) (hp : Ready p n w H s G)
    (hux : OnlineThin.inspectMore (Fintype.card U) (Fintype.card J) ≤ w)
    (hy : Delivers g y x Y 4 h) (ha : Delivers g a x M 4 h)
    (hr : Reduced e Y) (hs : Source g b Y) (hm : Small g b M) :
    Arrives g (insert p e y a) x (fun q V => Enlarged g b e Y M q (Matrix.of V))
      (99*w) (extendH n H s G h) := by
  let Z := clear e Y M
  let t := firstH n H h
  have he := first_expr e hp hy ha
  have hd : Expr g (Code.snd (A := A) (B := Mat U J)) (x,Z) Z 0 t :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,he.2⟩
  have ht : h ≤ t := by unfold t firstH; omega
  unfold insert
  refine (Arrives.keep he.1 ((OnlineThin.parsed hp.solve hd).bind
      (v := 60*w) (b := buildH n H t) ?_)).weaken
    (by omega) (by dsimp only [extendH,Thin.inspectH,t]; omega)
  rintro ⟨r,q⟩ _ ⟨P,f,hf,rfl⟩
  have hb := build_expr hp (hy.weaken le_rfl ht) he.2 hf
  refine Arrives.send hb.1 ?_
  exact ⟨by simpa using Fintype.card_le_of_embedding f,
    grow_normal hr hf,grow_source hs hm hf,append_top,fresh hf,rfl⟩


end

section
variable {I J T K : Type} [Fintype I] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq J]
    {m n p b d w H G u h : ℕ} {ε D : ℝ} {P : ℕ[X]} {A : Wire}
    [Field K] [DecidableEq K] {g : Gauge K} {x : A K}
    {Y : Matrix I J K} {M : Matrix T J K} {e : I → J}
    {y : Bank A I J} {a : Bank A T J}


variable [Address T] [Address J]

def load (q : Builder I J T) (e : I → J) (y : Bank A I J) (a : Bank A T J) :
    Flow A (Extended I J) :=
  .keep (.matrix a) (insert q e (Bank.pull .fst y) (Code.get .snd))

theorem loaded {q : Builder I J T} (hc : Ceiling G P)
    (hq : Ready q (8*width m) (raw D ε m d w (Fintype.card T))
      (H+Fintype.card T+1) (8*width (Fintype.card T)) (G*(8*width (Fintype.card T))))
    (hux : OnlineThin.inspectMore (Fintype.card T) (Fintype.card J) ≤ raw D ε m d w (Fintype.card T))
    (hy : Delivers g y x Y 4 h) (ha : Delivers g a x M 20 h)
    (hn : Reduced e Y) (hs : Source g u Y) (hm : Small g u M) :
    Arrives g (load q e y a) x (fun r V => Enlarged g u e Y M r (Matrix.of V))
      (work D ε m d w (Fintype.card T)) (P.eval (m+H+h)) := by
  have ht := hc m H _ h hq.rowsM
  have hu := area_bound (w := 20) (hq.rowsM.trans hq.fits) hq.ui
  have he := inserted e hq hux (hy.before (B := Mat T J) M)
    (Delivers.saved ha.small x) hn hs hm
  exact (Arrives.keep ha.pack he).weaken (by unfold Feeder.work; omega)
    ((max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans ht)


end

end
end Rank2.OnlineFeed

