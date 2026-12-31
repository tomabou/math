import Rank2.Large.Assembly
import Rank2.OnlineBatch.DyePair
import Rank2.OnlineBatch.DyeProfiles
import Rank2.OnlineBatch.DyeProject
import Rank2.Large.Colour

/-! Complete the color partition by solving the two quotients at the
selected band. Only the chosen row count determines the next family. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

open Assemble
variable {q : ℕ}

structure Partition (q : ℕ) (E : Type) [DecidableEq E] where
  data : Ledger (colours q) E
  index : ℕ
  upper : index ≤ q^2
  mid : Reader (Fin (q^2+2*index+1)) (Finset E)
  inner : Finset E
  inner_eq : inner=smaller (profile data) q index
  thin : Reader (Fin (q^2+2*index)) (Finset E)

def Partition.count (u : Partition q E) := q^2+2*u.index

def Partition.logical (u : Partition q E) : Assemble.Result q E :=
  ⟨profile u.data,u.index,u.mid.view,u.thin.view⟩

@[noinline, nospecialize] def finish (q : ℕ) (d : Ledger (colours q) E)
    (i : ℕ) (hi : i ≤ q^2) (S : Finset E) (he : 0<Fintype.card E)
    (hc : 6*charge (colours q) I E ≤ c := by decide) :
    EF' (Assemble.finish (catalogAt (I:=I) q) (profile d) q i S)
      Partition.logical c (3*limit (colours q)+8*fee I+13*fee E+199) := by
  let n := q^2+2*i
  have ha : n+1 ≤ colours q := by unfold colours n;omega
  have h₁ := (Nat.mul_le_mul_left 6 (charge_mono I E ha)).trans hc
  have h₂ := (Nat.mul_le_mul_left 6 (charge_mono I E (show n ≤ colours q by omega))).trans hc
  have h := hc
  unfold charge at h

  let a := 4*fee I+2*fee E+71
  let t := 2*limit (colours q)+9*fee E+53
  refine EF'.mono (a:=limit (colours q)+(t+(a+(a+1)+1)+1)+1)
    ?_ le_rfl (by unfold a t;omega)
  refine EF'.fetch (fun _ => find d n) (find_value d n) (find_work d n) (find_peak d n) ?_
  intro B hB
  have hq : sampleAt (profile d) q i = B.2 := congrArg Prod.snd hB.symm
  dsimp only [Assemble.finish]
  rw [hq]
  refine EF'.bind (a:=t) (b:=a+(a+1)+1) (fields d q i S (by omega)) ?_
  rintro ⟨⟨X,Y,Z⟩,hX⟩
  refine EF'.bind (a:=a) (b:=a+1) (inQuotient q (n+1) X Y he h₁) ?_
  intro T
  let z := (inQuotient (I:=I) q n B.2 Z he h₂).map (out:=Partition.logical (q:=q))
    (f:=fun v : Paint.Masks n E => (⟨profile d,i,T.1.view,v.1⟩ : Assemble.Result q E))
    (fun v : Bands n E => ⟨d,i,hi,T.1,X,hX,v.1⟩) (fun _ => rfl)
  exact z

end Rank2.Online.Batch.Dye
