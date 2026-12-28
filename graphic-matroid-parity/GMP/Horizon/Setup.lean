import GMP.Epoch.Link
import GMP.Near.Vista.Probe
import GMP.Tiered.Setup

/-!
# Numerical services used by one orientation of the near case

The two orientations share the account for evaluating a row on the
current tour. Each has its own static partition and replay register.
-/

namespace GMP.Horizon

open GMP.Search GMP.Search.Ordered.Input GMP.Panels GMP.Panels.FrozenChart
open GMP.Tour.History (Data)
open GMP.Epoch GMP.Queries
open GMP.Near.Engine (Batch)

variable {n m k c d j c₀ C extra rate cap : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {tr : Thick.Transparent F}
  {B : h.Bag} {b : Place h F ask c cap} {l : Sheet h F}
  {u : Front (Row n m)} {g : Row n m → Bool}
  {r y i : Row n m} {sel : ℕ} {ban : Classes.Ban}
  {e : Space F} {α : Duo (Space F)} {cpu : Runner (Space F)}
  {x x₁ x₂ : Batch 4} {f tiny : Bool}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts
  Near.Tier.probe Near.Vista.values Near.Stage.ports


def ports (F : Thick.Device W Data) (tr : Thick.Transparent F) (f : Bool) :=
  Near.Stage.ports f (projection F) (access F) ((inputs F).pack tr)

def values (b : Place h F ask c cap) (l : Sheet h F) (g : Row n m → Bool) :=
  Near.Vista.values F n (h.pack.1.1,b.store) (b.today l) l.quick (flag g)

abbrev Ready (b : Place h F ask c cap) (f : Bool) (c₀ extra : ℕ) (x : Batch 4) :=
  Tiered.Built f h b.contact b.cluster b.point b.store cap c₀ extra x

structure Plan (tr : Thick.Transparent F) (f tiny : Bool) (c₀ C rate : ℕ)
    (cpu : Runner (Space F)) : Prop where
  signed : Thick.Signed F
  total : Thick.Total F (fun _ => F.coefficient)
  tariff : Near.Vista.Tariff (inputs F) tr C
  admits : Near.Stage.Admits f (projection F) c₀
  tier : ∃ K, Near.Tier.Supports f K ∧ K ≤ rate
  correct : cpu.Correct (ports F tr f) f tiny c₀ 0

abbrev allowance (F : Thick.Device W Data) (C : ℕ) := C+3*F.coefficient

namespace Plan

variable (plan : Plan tr f tiny c₀ C rate cpu)
    (ready : Ready b f c₀ (allowance F C) x) (ok : b.Good B l)

include plan ready ok

theorem coordinates (g : Row n m → Bool) (u : Front (Row n m)) :
    Near.Pure.Coordinates x.s x.r ((inputs F).pack tr) (snap h u g (b.page l))
      (values b l g) x.extra :=
  plan.tariff.coordinates (x := x) (b.vista l) ready.valid.size plan.total
    b.base b.known ok.coord ready.extra.ge

theorem phase {V : Near.Short.Menu} (next : Near.Pure.Advances x.s V (l.menu x))
    (g : Row n m → Bool) (u : Front (Row n m)) :
    ∃ A D, Near.Engine.Phase x cpu.p.ports cpu.C (snap h u g (b.page l)) V (l.menu x)
      (values b l g) A D := by
  rw [plan.correct.port,plan.correct.bound]
  have w := ok.time
  have bound : 96*l.ledger.time ≤ x.cuts := by rw [ready.cuts]; omega
  have slots : l.ledger.time+1 ≤ x.b := by rw [ready.b_eq]; omega
  exact plan.admits (x := x) ready.valid ok.primed (b.present l) next bound slots
    (fun _ => plan.coordinates ready ok g u)

end Plan
end GMP.Horizon

/-! # Turning a global numerical probe into a rectangle query -/

namespace GMP.Horizon

open GMP.Search GMP.Search.Ordered.Input GMP.Panels GMP.Panels.FrozenChart
open GMP.Tour.History (Data)
open GMP.Epoch GMP.Queries
open GMP.Near.Engine (Batch)

variable {n m k c d j c₀ C extra rate cap : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {tr : Thick.Transparent F}
  {B : h.Bag} {b : Place h F ask c cap} {l : Sheet h F}
  {u : Front (Row n m)} {g : Row n m → Bool}
  {r y i : Row n m} {sel : ℕ} {ban : Classes.Ban}
  {e : Space F} {α : Duo (Space F)} {cpu : Runner (Space F)}
  {x x₁ x₂ : Batch 4} {f tiny : Bool}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts
  Near.Tier.probe Near.Vista.values Near.Stage.ports


def face (b : Place h F ask c cap) (r : Row n m) :=
  Console.face ((h.pack.1.1,b.store),false,r.val)

noncomputable def command (b : Place h F ask c cap) (B : h.Bag)
    (r y : Row n m) (sel j : ℕ) : Near.Tier.Request :=
  ((Tree.capacity n m,h.rank r-1),(B.purpose r y sel,face b r,face b y),j)

noncomputable def slot (b : Place h F ask c cap) (l : Sheet h F) (B : h.Bag)
    (r y : Row n m) (sel j : ℕ) : Near.Tier.Input :=
  Near.Tier.draw h b.point b.contact b.cluster l.atlas (h.rank r-1) j
    (B.purpose r y sel,face b r,face b y)

theorem shown (b : Place h F ask c cap) (on : B.sense true r) (pos : 0 < h.rank r) :
    Shown false (h.token r) (face b r) :=
  ⟨rfl,h.virtual_access b.lib b.stored (B.known on) false (fun _ => pos)⟩

theorem encode (v : Valid h u g (b.page l) e) (B : h.Bag)
    (r y : Row n m) (sel : ℕ) (ban : Classes.Ban) :
    direction (e,Direct.request B r y sel ban) =
      (InitialRank.forward (h.rank r-1),command b B r y sel (Hues.reference (e.2.1.1.2,ban)).1) := by
  rw [v.desc]
  rfl

theorem select (v : Valid h u g (b.page l) e) (f : Bool) (B : h.Bag)
    (r y : Row n m) (sel j : ℕ) :
    preparePrompt f (publish e (command b B r y sel j)) =
      Near.Tier.probe f (slot b l B r y sel j) := by
  rw [v.desc]
  rfl

theorem visible (guard : Guard B g) (i : Row n m) (yes : flag g i.val = true) :
    B.sense true i := by
  rw [flag,dite_eq_left i.isLt] at yes
  exact guard i yes

theorem charge {z b : ℕ} (time : l.ledger.time ≤ cap) (small : b ≤ rate)
    (bound : z ≤ b*Near.Atlas.fee l.ledger.time) :
    z ≤ rate*Near.Atlas.fee cap :=
  bound.trans (Nat.mul_le_mul small (Nat.succ_le_succ
    (Time.width_mono (Nat.mul_le_mul_left 24 time))))

end GMP.Horizon

/-! # The provisional geometric test and the exact replay test answer the same query -/

namespace GMP.Horizon

open GMP.Search GMP.Search.Ordered.Input GMP.Panels GMP.Panels.FrozenChart
open GMP.Tour.History (Data)
open GMP.Epoch GMP.Queries
open GMP.Near.Engine (Batch)

variable {n m k c d j c₀ C extra rate cap : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {tr : Thick.Transparent F}
  {B : h.Bag} {b : Place h F ask c cap} {l : Sheet h F}
  {u : Front (Row n m)} {g : Row n m → Bool}
  {r y i : Row n m} {sel : ℕ} {ban : Classes.Ban}
  {e : Space F} {α : Duo (Space F)} {cpu : Runner (Space F)}
  {x x₁ x₂ : Batch 4} {f tiny : Bool}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts
  Near.Tier.probe Near.Vista.values Near.Stage.ports


theorem read_eq : (ports F tr f).read = access F := by
  unfold ports Near.Stage.ports
  rfl

theorem filter_eq : (ports F tr f).filter = (inputs F).pack tr := by
  unfold ports Near.Stage.ports
  rfl

theorem Plan.responds (plan : Plan tr f tiny c₀ C rate cpu)
    (ready : Ready b f c₀ (allowance F C) x) (ok : b.Good B l)
    (msg : Direct.Admissible B u r y sel ban)
    (off : (B.filterAt r y sel false).1 = false)
    (guard : Guard B g) (v : Valid h u g (b.page l) e)
    (side : f = InitialRank.forward (h.rank r-1)) :
    let j := (Hues.reference (e.2.1.1.2,ban)).1
    let z := Near.Tier.probe f (slot b l B r y sel j)
    Supports cpu x (snap h u g (b.page l)) (l.menu x) (values b l g)
      (publish e (command b B r y sel j)) z.1
      (Near.Tier.wanted B u r y sel) (Near.Tier.target B u r y sel ban) ∧
    z.2 ≤ rate*Near.Atlas.fee cap := by
  have small : h.rank r-1 < k+1 := by have := h.rank_bound r; omega
  have grade : h.rank r = h.rank r-1+1 := by have := msg.1.high; omega
  have high := shown b msg.1.first msg.1.high
  have low := shown b msg.1.second (msg.1.same ▸ msg.1.high)
  have base := b.thin small
  obtain ⟨ref,av⟩ := v.ref ban
  obtain ⟨K,answer,limit⟩ := plan.tier
  obtain ⟨tested,cost⟩ := answer (x := x) (b := snap h u g (b.page l)) ready.valid
    b.stored b.prepared ok.primed base ok.flight ok.recorded msg.1 grade msg.2 side off
    high low ref av
  refine ⟨⟨?_,tested.goal⟩,charge ok.time limit cost⟩
  rw [plan.correct.side,plan.correct.straight,plan.correct.port]
  refine ⟨?_,tested.legal,tested.matchTest,tested.exact,?_,?_⟩
  · rw [read_eq]
    exact names _ ready.valid.size.le
  · intro _
    rw [filter_eq]
    exact plan.coordinates ready ok g u
  intro _
  rw [filter_eq]
  let j := (Hues.reference (e.2.1.1.2,ban)).1
  have fresh := (v.publish (command b B r y sel j)).mem
  obtain ⟨_,reader⟩ := ok.rank
  have phys : Near.Vista.Correct F B (b.today l) l.quick :=
    Near.Vista.physical plan.signed b.base b.accurate b.known ok.coord ok.actual reader
  have here := b.vista (g := g) (u := u) l
  have fee := here.budget plan.total b.base b.known ok.coord fresh
  exact plan.tariff.probe (x := x) phys here fresh fee (fun z => v.active z.val)
    (visible guard) ready.extra.ge (j := j) rfl ready.valid b.stored b.prepared ok.primed
    base ok.flight ok.recorded msg.1 grade msg.2 side off high low av

end GMP.Horizon

/-! # A single query is sent to exactly one of the two orientations -/

namespace GMP.Horizon

open GMP.Search GMP.Search.Ordered.Input GMP.Panels GMP.Panels.FrozenChart
open GMP.Tour.History (Data)
open GMP.Epoch GMP.Queries
open GMP.Near.Engine (Batch)

variable {n m k c d j c₀ C extra rate cap : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {tr : Thick.Transparent F}
  {B : h.Bag} {b : Place h F ask c cap} {l : Sheet h F}
  {u : Front (Row n m)} {g : Row n m → Bool}
  {r y i : Row n m} {sel : ℕ} {ban : Classes.Ban}
  {e : Space F} {α : Duo (Space F)} {cpu : Runner (Space F)}
  {x x₁ x₂ : Batch 4} {f tiny : Bool}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts
  Near.Tier.probe Near.Vista.values Near.Stage.ports


variable (left : Plan tr true tiny c₀ C rate α.l) (right : Plan tr false tiny c₀ C rate α.r)
  (first : Ready b true c₀ (allowance F C) x₁) (second : Ready b false c₀ (allowance F C) x₂)

include left right first second

theorem route (ok : b.Good B l) (msg : Direct.Admissible B u r y sel ban)
    (off : (B.filterAt r y sel false).1 = false)
    (guard : Guard B g) (v : Valid h u g (b.page l) e)
    (o : Stock α x₁ x₂) :
    Routed o B u g (b.page l) (menus l x₁ x₂) (values b l g) e r y sel ban
      (rate*Near.Atlas.fee cap) := by
  simp only [Routed,encode v,select v,Duo.Offered]
  cases side : InitialRank.forward (h.rank r-1)
  · exact right.responds second ok msg off guard v side.symm
  exact left.responds first ok msg off guard v side.symm

theorem link (tx : x₁.tiny = tiny) (ty : x₂.tiny = tiny) :
    Nonempty (Link b α x₁ x₂ rate) := by
  refine ⟨⟨values b,?_,?_,?_⟩⟩
  · intro S e valid
    exact Duo.launch_spec (a := α) left.correct right.correct first.fits second.fits tx ty valid
  · intro B l u g V ok ls rs
    exact ⟨rfl,rfl,left.phase first ok ls g u,right.phase second ok rs g u⟩
  intro B l u g e r y sel ban ok msg off guard v o
  exact route left right first second ok msg off guard v o

end GMP.Horizon

/-!
# Uniform numerical service for the near case

The runner programs and their constants depend on the coordinate
procedure and on the choice of regime. They are selected before any
input instance, starting solution or ledger is given.
-/

namespace GMP.Horizon

open GMP.Search GMP.Search.Ordered.Input GMP.Panels GMP.Panels.FrozenChart
open GMP.Tour.History (Data)
open GMP.Epoch GMP.Queries
open GMP.Near.Engine (Batch)

variable {n m k c d j c₀ C extra rate cap : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {tr : Thick.Transparent F}
  {B : h.Bag} {b : Place h F ask c cap} {l : Sheet h F}
  {u : Front (Row n m)} {g : Row n m → Bool}
  {r y i : Row n m} {sel : ℕ} {ban : Classes.Ban}
  {e : Space F} {α : Duo (Space F)} {cpu : Runner (Space F)}
  {x x₁ x₂ : Batch 4} {f tiny : Bool}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts
  Near.Tier.probe Near.Vista.values Near.Stage.ports


theorem supply (F : Thick.Device W Data) (signed : Thick.Signed F)
    (tr : Thick.Transparent F) (total : Thick.Total F (fun _ => F.coefficient))
    (tiny : Bool) :
    ∃ (α : Duo (Space F)) (c₀ extra rate : ℕ),
      100 ≤ c₀ ∧ extra ≤ c₀ ∧ 0 < α.l.A ∧ 0 < α.r.A ∧
      ∀ {n m k cap c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
        {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
        {ask : Shelf.Get W} {x y : Batch 4} (b : Place h F ask c cap),
        Tiered.Built true h b.contact b.cluster b.point b.store cap c₀ extra x →
        Tiered.Built false h b.contact b.cluster b.point b.store cap c₀ extra y →
        x.tiny = tiny → y.tiny = tiny → Nonempty (Link b α x y rate) := by
  obtain ⟨C,tariff⟩ := Near.Vista.Inputs.tariff (inputs F) tr
  obtain ⟨L,ls⟩ := Near.Stage.phases true (projection F)
  obtain ⟨R,rs⟩ := Near.Stage.phases false (projection F)
  obtain ⟨P,pt⟩ := Near.Tier.supported true
  obtain ⟨Q,qt⟩ := Near.Tier.supported false
  let c₀ := 100+allowance F C+L+R
  obtain ⟨a,ac⟩ := Runner.supply (ports F tr true) true tiny c₀ 0
  obtain ⟨b,bc⟩ := Runner.supply (ports F tr false) false tiny c₀ 0
  have left : Plan tr true tiny c₀ C (P+Q) a :=
    ⟨signed,total,tariff,ls _ (by omega),⟨P,pt,Nat.le_add_right ..⟩,ac⟩
  have right : Plan tr false tiny c₀ C (P+Q) b :=
    ⟨signed,total,tariff,rs _ (by omega),⟨Q,qt,Nat.le_add_left ..⟩,bc⟩
  refine ⟨⟨a,b⟩,c₀,allowance F C,P+Q,by omega,by omega,ac.pos,bc.pos,?_⟩
  intro n m k cap c G s t archive h ask x y env first second tx ty
  exact link (α := ⟨a,b⟩) left right first second tx ty

end GMP.Horizon
