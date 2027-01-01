import FastLDMI.Blocking.Pipe.Wide.Statement
import FastLDMI.Blocking.Pipe.Tier.Readable

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Tools} {ω : BandInput.Swift.Reader} {τ w : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index d → Index d} {A B : Sq K d.capacity}
    {S T P H R U : SetOf d} {s : Sheet d.capacity} {f : Forecast d.capacity K}
    {bal : Curve.Balanced d} {c₀ : Archive.Context d K} {m₀ : Archive.State d K}
    {axis : Axis (Index d)} {z₀ z₁ : Physical d.capacity K} {ll rr : List (Group d.capacity K)}
    {r₁ : Authority d.capacity K} {u v i j : Index d}

variable {y y₁ : Chest d K} {z : PacketInput d K} {D₀ : Table d.capacity K}
    {F₀ : SetOf d} {X : Group d.capacity K} {items : List (Record d.capacity K)}

variable {ans : Answer d K} {report : Result (Answer d K)} {move move₁ : Movement d K}
    {parcel : Extract d.capacity K} {m₁ : Archive.State d K} {pkt : Physical.Packet K d.capacity}
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

def replaced (θ : MM.Kernels) (bal : Curve.Balanced d)
    (table : Local d K) (s : Sheet d.capacity)
    (S P : SetOf d) (ll : List (Group d.capacity K)) (pkt : Physical.Packet K d.capacity) :=
  Change.post θ (standard bal) 0 table s (domain (S \ P) (idle P ll)) S pkt

namespace Event
variable (cert : Hit axis g A ω x bal k p quota w c τ y c₀ f s t report pay₀ r₁ P i j X items)
  (region : Region g A y.terms (zones y.stack.path) δ V)
include cert region

variable (v₁ : Turn A δ V (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt)
include v₁

theorem refreshed {r : ℕ} (a : Permit θ d.capacity r C) :
    let L := replaced θ bal report.value.cache s y.terms P r₁.tag.path pkt
    Tier.Event.Readable bal s (domain (y.terms \ P) (idle P r₁.tag.path)) y.terms
      f.finish.date pkt report.value.cache L.value ∧ Wall.height L.value 0 := by
  obtain ⟨n,h⟩ := range cert region v₁
  obtain ⟨h₀,y₀⟩ := Change.post_ok (z:=0) (L:=d.side*d.side) a n h
    (Diagonal.shallow cert.panel.proof.zero d.side) (Nat.le_add_right ..)
    (standard bal) s (domain (y.terms \ P) (idle P r₁.tag.path)) y.terms
  exact ⟨⟨Diagonal.shallow h₀ _,fun j _ i _ => y₀ j i⟩,h₀⟩

theorem record (q : Tier.Event.Readable bal s
    (domain (y.terms \ P) (idle P r₁.tag.path)) y.terms f.finish.date pkt report.value.cache table)
    (ht : Wall.height table 0) (hw : z₁.table.pending.length ≤ w) :
    ∃ c₁, Statement x bal y c₀ f s report r₁ P z₁
      (resume x bal y s f report.value r₁ P z₁ table) c₁ := by
  have r := cert.panel.stage
  have a := r.arrival
  have t := cert.panel.proof
  have w := cert.won
  have l := follow cert region v₁
  have e := area cert region
  obtain ⟨R,g⟩ := t.admit w (r.fence cert.context.visit.now) l cert.grant ht hw
    (fun E du i hi live j hj p c => by
      have m := Change.monotone cert.context cert.picked e v₁ du hi live
      exact (q.holds _ hj i (.inl hi) p m).trans ((congrArg (·+_) c).trans
        (Change.entry cert.context cert.picked e v₁ du hi live hj)))
    (fun i h₀ hi j hj p => by
      rw [q.holds _ hj i (.inr (mem_horizon.mp h₀)) p (fun _ _ => Change.idle_row hi)]
      exact add_eq_left.mpr (Change.idle_row hi))
  obtain ⟨u,e⟩ := t.next_ready g
  obtain ⟨E,y₀⟩ := Route.Works.dual a.upper w.2.1
  have z := l.2 _ y₀
  let L := resume x bal y s f report.value r₁ P z₁ table
  have i₀ : L.value.active = R \ (y.terms \ P) := u.active
  have t₀ : R = Active.survivors (packet y s f).raw E y.terms (domain y.terms r₁.tag.path) P
      (domain (y.terms \ P) (idle P r₁.tag.path)) := identical_paths u.reachable z.paths
  obtain ⟨y₁,y₂⟩ := live_bounds (S:=y.terms) (P:=P) (ll:=r₁.tag.path)
    (T:=R) u.reachable.2.1 u.reachable.1 i₀
  refine ⟨_,u.shrink y₁ y₂,rfl,rfl,rfl,rfl,⟨E,y₀,?_⟩,?_⟩
  · exact i₀.trans (congrArg (fun R => R \ (y.terms \ P)) t₀)
  intro w₀ c' τ' cover l b h
  have m := (t.reprice cover l b).success_charge (g.reprice (y₀:=report) h)
  rw [r.length] at m
  exact ⟨_,m,cert.panel.tallied e⟩

end Event

end
end FastLDMI.Blocking.Tree.Tier.Wide
