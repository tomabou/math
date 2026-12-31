import Rank2.OnlineBristle.Solver
import Rank2.OnlineBristle.Scope
import Rank2.OnlineBristle.Provision
import Rank2.Forest.TurnBanks

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Elim Code Run Forest.Space Forest.Bristle OnlineThin Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Address I] [Field K] [DecidableEq K] {g : Gauge K} {x : A K}
    {h p G : ℕ} {D ε : ℝ} {P : ℕ[X]} {C : UniformMM.Config} {M : Matrix I (Line m) K}
    {y : Bank A I (Line m)}

noncomputable def localRows (C : UniformMM.Config)
    (f : Line m → Bool) (e : I → Line m) (y : Bank A I (Line m)) :=
  let T := InsideRows f e
  grant (Fintype.card I) (select C (Fintype.card T) (fun (i : T) j => Turn.off f y i.val j))

theorem local_stable (C : UniformMM.Config)
    (f : Line m → Bool) (e : I → Line m) (y : Bank A I (Line m)) :
    Stable (localRows C f e y) := Stable.forward _ (stable_select C _ _)

theorem local_ok {f : Line m → Bool} {e : I → Line m}
    (hd : 0 < D) (hε : 0 < ε) (hs : Ready C G D ε) (hp : Height G P)
    (ht : Fintype.card (InsideRows f e) ≤ 2*k) (hy : Delivers g y x M 4 h) (hh : 2 ≤ h) :
    let t := Fintype.card (InsideRows f e)
    Selects g (localRows C f e y) x
      (fun r => r.1 ≤ t ∧ Hits (supplement f e M) r.2)
      (3*Fintype.card I+(t * capacity (D+80) ε m k - 10*m*t)) (P.eval (m+k+h)) :=
  grant_ok _ (select_ok hd hε hs hp ht ((Turn.off_ok hy hh f).rows Subtype.val id))

variable [Listing I]
@[macro_inline] def localFF (C : UniformMM.Config) (f : Line m → Bool)
    (e : I → Line m) (hy : ∀ i j, EC (y i j) c a) (hi : Listing.fee I ≤ 64)
    (hc : basisCost ≤ c) (ha : a+160 ≤ c) :
    FF (localRows C f e y) c 4096 := by
  let p := fun i => f (e i)
  let t := restrict p
  refine FF'.mono (supply (a:=2048) (i:=t.val) (fun _ => restrict p) rfl
    (restrict_work p) rfl ?_ (by unfold basisCost at *;omega)) le_rfl (by omega)
  intro r _
  let _ := r.listing
  have hu : Fintype.card (InsideRows f e) = r.size := r.count.symm
  rw [hu]
  refine guardedSelect (a:=a+8) C r.size ?_ (by change 1 ≤ 64;decide) hc (by omega)
  intro i j
  unfold Turn.off
  split
  · emit_ec
  exact (hy i.val j).up (by omega)

@[macro_inline] def localMark (C : UniformMM.Config) (f : Line m → Bool)
    (e : I → Line m) (hy : ∀ i j, EC (y i j) c a) (hi : Listing.fee I ≤ 64)
    (hc : basisCost ≤ c) (ha : a+160 ≤ c) :
    UniformForest.Marks (localRows C f e y) id c 4097 :=
  harvest ⟨0,Fin.elim0,fun i => Fin.elim0 i⟩ (local_stable C f e y)
    (localFF C f e hy hi hc ha)

end Rank2.OnlineBristle

