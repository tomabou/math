import Rank2.UniformForest.Index

/-! Complete control update between consecutive arithmetic phases.
Both the old and new arrays use m rows. Their number of trees may
change and is not an input to any of these loops. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}

open Circuit
variable {B D W : Support m}
variable {e : Notes m p} {j : Bits m} {S : Y.Stamps} {c : Y.nodes → Bool}
variable {O : Memory m p} {H : Tracks O Y} {T : Finset Y.nodes}
namespace Step

structure Output (m p : ℕ) where
  details : ScanResult m p
  memory : Layout m p
  index : Index m

def run (x : Input m p) (l : ReportsAt m p) : Run (Output m p) :=
  pass (scan x) fun t =>
  pass (finish x t l) fun y =>
  pass (index y.heads) fun i =>
    .step ⟨t,y,i⟩ 12

structure Done (H : Tracks O Y) (T : Finset Y.nodes) (z : P.Report) (a : Fin m → Fin 2)
    (y : Output m p) : Prop where
  pre : Reached H T P y.details
  update : Installed (Draft.contract z a) y.memory
  order : Indexed y.memory.heads y.index

def total (m : ℕ) := scanW m + 4 + (finishW m + 4 + (indexW m + 4 + 12))

theorem total_le (m : ℕ) :
    total m ≤ 510000 * (m+1) * Online.rate (Scan.allowance m) := by
  have hs := Scan.observe_bound m
  have hh := Saved.group_budget m
  have hr := Online.rate_large (Scan.allowance m)
  unfold total scanW finishW indexW Events.rebuildW fillW
  generalize Online.rate (Scan.allowance m) = r at *
  nlinarith

variable {x : Input m p} {l : ReportsAt m p}

theorem correct (h : Ready H T P x) (hl : Reported z a l) :
    Post (run x l) (total m) 0 (Done H T z a) := by
  refine (scan_ok h).pass (b':=0) (w':=_) ?_
  intro t ht
  refine (finish_ok h ht hl).pass (b':=0) (w':=_) ?_
  intro y hy
  exact (index_ok y.heads).pass (b':=0) (w':=12)
    fun i hi => ⟨⟨ht,hy,hi⟩,le_rfl,le_rfl⟩

theorem online (h : Ready H T P x) (hl : Reported z a l) :
    Post (run x l) (510000 * (m+1) * Online.rate (Scan.allowance m)) 0 (Done H T z a) :=
  (correct h hl).mono (total_le m) le_rfl

namespace Done
variable {y : Output m p}

@[macro_inline] def state (y : Output m p) (h : Done H T z a y) : State m p :=
  restore y.memory (plain_contract z a) h.update

theorem exact (h : Done H T z a y) : (state y h).model = Draft.contract z a :=
  restored _ (plain_contract z a) h.update

theorem groups (h : Done H T z a y) : (state y h).saved.Grouped y.index.owners :=
  h.order.groups (state y h).saved

theorem roots (h : Done H T z a y) : (state y h).saved.Roots y.index.roots :=
  h.order.list (state y h).saved

open scoped Classical in
theorem count (h : Done H T z a y) :
    y.index.roots.count 0 = Fintype.card P.Nodes := by
  have he := h.roots.number
  change y.index.roots.count 0 = (fun u : Memory m p => Fintype.card u.nodes) (state y h).model at he
  rw [h.exact] at he
  exact he

theorem extras (h : Done H T z a y) :
    y.details.ledger.extra.count 0 = (H.extra T P).card :=
  h.pre.arranged.extra.number

end Done
end Step
end Rank2.UniformForest
