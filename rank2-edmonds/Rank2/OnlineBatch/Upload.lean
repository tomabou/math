import Rank2.OnlineBatch.Stream

/-! Full upload with dynamic address preparation. The final scan pays
for the initial list of groups. The writes pay for all streamed rows. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m c : ℕ} {W : Wire}

def gatherRows (p : Districts (Fin m)) (D : Finset (Fin m)) :=
  chain (orderedRun D) (streamRun p)

theorem gatherRows_ok (p : Districts (Fin m)) (D : Finset (Fin m)) :
    (gatherRows p D).val = Site.stream p.logical (ordered D) ∧
    (gatherRows p D).peak=0 := by
  simp only [gatherRows,chain,(orderedRun_ok _).1,(orderedRun_ok _).2.2,
    (stream_value _ _).1,(stream_value _ _).2,Nat.zero_max,and_self]

theorem gatherRows_cost (p : Districts (Fin m)) (D : Finset (Fin m)) :
    (gatherRows p D).work ≤ listCost 40 (m+(Site.stream p.logical (ordered D)).length) := by
  let n := m+(Site.stream p.logical (ordered D)).length
  have hd : D.card ≤ m := by simpa using D.card_le_univ
  have hm : m ≤ n := Nat.le_add_right ..
  have hl : D.card+(Site.stream p.logical (ordered D)).length ≤ n :=
    Nat.add_le_add_right hd _
  have hu := Nat.mul_le_mul (limit_mono hm) hl
  have hv := Nat.mul_le_mul (limit_mono (hd.trans hm)) (hd.trans hm)
  have h := (orderedRun_ok D).2.1
  have t := stream_cost p (ordered D)
  have hn : 2 ≤ limit n := by unfold limit;omega
  rw [Nat.mul_assoc 256] at h
  rw [Nat.mul_assoc 20000,length_ordered] at t
  change (gatherRows p D).work ≤ listCost 40 n
  simp only [gatherRows,chain,(orderedRun_ok _).1,listCost,Nat.mul_assoc 512,
    Nat.mul_succ (limit n)]
  omega

theorem upload_price (p : Zones (Fin m)) (D : Finset (Fin m)) :
    Toll (Site.upload (W:=W) p D) (m+(Site.stream p (ordered D)).length) := by
  rw [Site.upload]
  refine Toll.weaken (Toll.runOn (Toll.map (Toll.gather _ _) _) (AtLeast.writeAll _)) ?_
  rw [length_ordered,Finset.card_univ,line_card]
  omega

@[macro_inline] def upload (p : Districts (Fin m)) (D : Finset (Fin m))
    (hc : 50 ≤ c := by decide) :
    EF (Site.upload (W:=W) p.logical D) c 57 := by
  refine EF'.mono (c:=c-40+40) ?_ (by omega) le_rfl
  refine EF'.prepareEq (fun _ => gatherRows p D) (gatherRows_ok p D).1
    (gatherRows_cost p D) (gatherRows_ok p D).2 ?_ (upload_price _ _)
  intro l hl
  rw [Site.upload,← hl]
  exact (EF.extractSet (c:=c-40) EC.arg
    (by change 1+3+4 ≤ _;omega)).runOn (EC.writeAll l (by change 3+2 ≤ _;omega))

end Rank2.Online.Batch
