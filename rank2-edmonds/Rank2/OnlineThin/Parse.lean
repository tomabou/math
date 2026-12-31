import Rank2.OnlineLocal.Guard
import Rank2.OnlineThin.Locate
import Rank2.OnlineThin.Speed

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J]
    [Field K] [DecidableEq K] {g : Gauge K} {x : A K} {h u : ℕ}
    {M : Matrix I J K} {y : Code A (Mat I J)} {p : Solve I J}

noncomputable def parse (p : Solve I J) (y : Code A (Mat I J)) :
    Flow A (fun _ : Choice J => Both A (Answer I J)) :=
  .keep (.seq y p) locate

theorem parsed (hp : Gauss p w n H) (hm : Expr g y x M u h) :
    Arrives g (parse p y) x (Parsed x M)
      (u+(w+inspectMore (Fintype.card I) (Fintype.card J))) (inspectH n H h) := by
  obtain ⟨r,P,hr,hv⟩ := hp K g h M hm.2
  obtain ⟨he,f,hf⟩ := pin hv
  subst r
  have hl := located (x:=x) (g:=g) (keys (nonzero (actualFlags P))).1 P
  unfold Selects at hl
  refine (Arrives.keep (seq_meets hm.1 hr) (hl.change ?_)).weaken
    (by omega) (by unfold inspectH;omega)
  rintro s z ⟨rfl,rfl⟩
  exact ⟨P,f,hf,rfl⟩

noncomputable def identify (p : Solve I J) (y : Code A (Mat I J)) :
    Select A (Choice J) :=
  (parse p y).bind fun r => .send r .fst

theorem identified (hp : Gauss p w n H) (hm : Expr g y x M u h) :
    Selects g (identify p y) x
      (fun z => z.1 ≤ Fintype.card I ∧ Space.Hits M z.2)
      (u+(w+inspectMore (Fintype.card I) (Fintype.card J))) (inspectH n H h) := by
  unfold identify Selects
  refine ((parsed hp hm).bind (v := 0) (b := 0) ?_).weaken le_rfl
    (max_eq_left (Nat.zero_le _)).le
  rintro z _ ⟨P,f,hf,rfl⟩
  exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩
    ⟨⟨by simpa using Fintype.card_le_of_embedding f,Space.pivot_hits hf⟩,rfl⟩

variable [Listing I] [Listing J]

@[macro_inline] def parseFF (hi : Listing.fee I ≤ 64) (hj : Listing.fee J ≤ 64)
    (hp : EC p c b) (hy : EC y c a) (hc : basisCost ≤ c) :
    FF (parse p y) c (1+(a+b+1)+1+0+1) :=
  FF'.keep (b:=a+b+1) (b':=0) (hy.seq hp) ((locateFF hi hj).mono hc le_rfl)

@[macro_inline] def identifyRaw (hi : Listing.fee I ≤ 64) (hj : Listing.fee J ≤ 64)
    (hp : EC p c b) (hy : EC y c a) (hc : basisCost ≤ c) :
    FF (identify p y) c (a+b+16) := by
  refine FF'.mono ((parseFF hi hj hp hy hc).bind (b':=2) (fun z =>
    FF'.send (V:=fun _ : Choice J => A) (view:=id) z EC.fst)) le_rfl (by omega)

end Rank2.OnlineThin

