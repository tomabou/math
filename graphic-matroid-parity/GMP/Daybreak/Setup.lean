import GMP.Daybreak.Assemble
import GMP.Daybreak.Invoice
import GMP.Dawn.Setup
import GMP.Dated.Setup
import GMP.Tiered.Setup

/-!
# Complete physical preparation for both near-regime engines

All tables and the tagged page are produced by one checked procedure.
Both mutable reserves and the allowance for the press are already paid
when the two numerical engines receive these data.
-/

namespace GMP.Daybreak

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

variable {ask : Shelf.Get W} {prep : Shelf.ReadWords W} {c : ℕ}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts
attribute [local irreducible] Dawn.prepare Dated.prepare Tiered.prepare enroll prepare

theorem prepare_spec (F : Thick.Device W Data)
    (works : Thick.WorksNear F ask c Tour.History.current rankBudget 2)
    (read : Shelf.WordLaw prep ask c) (c₀ : ℕ) :
    ∃ A : ℕ, ∀ {n m k cap extra : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
      {h : FrozenChart G s t k a} {L : Trail.Library} {w : W}
      {v : Data} {U : Plugs.Store} {cmd : Kernel.Params},
    Budget.Shape n m k → 0 < k → Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ) →
    cap = Capped.cap n k → Change.Lineage G.matrix s t h.code → Routes.Named a.paths t →
    Trail.Valid h L → Shelf.Certified h ask c w v → Plugs.Materialized (k,L,h.pack.1.1) U →
    cmd.1 = 2*k+1 → cmd.2.1 = cap → 100 ≤ c₀ → extra ≤ c₀ →
    ∃ (b : Epoch.Place h F ask c cap) (l : Epoch.Sheet h F) (x y : Near.Engine.Batch 4),
      let z := prepare prep F (Delta.opening h L w v U cmd true)
      z.1.1 = Shelf.static h L w v U ∧ z.1.2.1 = (Tiered.item x,Tiered.item y) ∧
      b.Good h.emptyBag l ∧ l.ledger.time = 0 ∧ b.point = v.1.1 ∧
      b.library = L ∧ b.store = U ∧
      Epoch.Valid h (h.atStart true) (h.atStart true).keep (b.page l) z.1.2.2 ∧
      Tiered.Built true h b.contact b.cluster b.point b.store cap c₀ extra x ∧
      Tiered.Built false h b.contact b.cluster b.point b.store cap c₀ extra y ∧
      z.2 + Direct.bank (h.atStart true) z.1.2.2.2.1.1 +
        Press.advance cap k b.fee ≤ A*(m*Time.width n) := by
  obtain ⟨A,r,initial⟩ := Dawn.prepare_spec F works read
  obtain ⟨B,tier⟩ := Tiered.prepare_spec c₀
  obtain ⟨ρ,C,e,D,dated⟩ := Dated.prepare_spec
  obtain ⟨J,cost⟩ := first_charge F C e D
  refine ⟨A+B+registry+J+4*r+3,?_⟩
  intro n m k cap extra G s t a h L w v U cmd
    sh pos lo cutoff line named lib cert stored len days enough small
  have total : cap*(2*k+1)^2 ≤ n := by rw [cutoff]; exact NearCost.square sh lo
  have bound : cap*(2*k+1) ≤ n := (Nat.mul_le_mul_left _ (Nat.le_self_pow
    (by decide : 2 ≠ 0) (2*k+1))).trans total
  obtain ⟨u,cs,M,R,L',w',d,E₀,K,fee,T,ℓ,z,init,context,prepared,base,_,known,
    makes,_,day,time,reg,snap,reserve,paid⟩ :=
    initial sh line named lib cert stored total len days
  obtain ⟨x,y,geo,left,right,price⟩ :=
    tier sh lo cutoff context cert.size lib stored enough small
  obtain ⟨same,active,stamp⟩ := enroll_spec sh h
  have accurate := works base w'
  have limit : ℓ.time ≤ cap := time.trans_le (Nat.zero_le _)
  obtain ⟨q,z₀,s',placed,primed,good,first,reader,today⟩ :=
    dated (P := v.1.1) sh prepared accurate known day.flight reg snap limit
  let b : Epoch.Place h F ask c cap :=
    ⟨L,U,stored,v.1.1,u,cs,M,R,prepared,L',w',base,d,known,accurate,
      E₀,K,fee,makes,bound,pos⟩
  let l : Epoch.Sheet h F := ⟨T,ℓ,Press.blank n k K z,z₀,s',q⟩
  have ok : b.Good h.emptyBag l := by
    refine ⟨day.flight,reg,?_,day.limit,primed,good,ρ,reader⟩
    change ℓ.Present (Press.wall k cap true) (Tracks.span n) s'.1
    rw [first]
    exact snap
  have shape : (Dawn.prepare prep F (Delta.opening h L w v U cmd true)).1 =
      full b l (Shelf.static h L w v U) v := by
    change _ = (_,_,_,(Tree.capacity n m,k,ℓ.time),_,_,_,_,_,_)
    rw [time]
    exact init
  have output := assembled b l shape geo same placed
  refine ⟨b,l,x,y,?_⟩
  dsimp only
  rw [output]
  refine ⟨rfl,rfl,ok,time,rfl,rfl,rfl,registered b l active,left,right,?_⟩
  have pw := Time.width_pos sh.vertices
  exact setup_bound (Nat.mul_pos sh.pairs pw) (Nat.le_mul_of_pos_right m pw)
    paid price stamp (today.trans (cost sh lo cutoff)) reserve

end GMP.Daybreak
