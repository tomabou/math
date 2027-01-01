import FastLDMI.PageAudit.Scan
import FastLDMI.Execution.Control.Pack
import FastLDMI.Blocking.Pipe.Tier.LiteBlend

namespace FastLDMI.PageAudit
open LDMI Steps
open Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Spool
open Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Lite.PeakAudit Control
open Arithmetic.Trigger

noncomputable section
variable {n k : ℕ} {K : Type} [Field K] [DecidableEq K]

/-! Packing from a resident flat row. Both numerical results and support summaries are
compared to the public interface. The page complement is never read. -/

structure Space (n : ℕ) (K : Type) where
  raw : Fin n → K
  table : ℕ → Page (Fin n) K

def pack (s : Domain (Fin n)) (x : Fin n → K) (old : Space n K) (l : List (Inventory n)) :
    Evaluation (Lite.Row (Fin n) K) :=
  let d := dense (clearLane s x) old.raw
  let p := walk (.direct x) old.table s.levels l
  let b := lightRun p.value.sources x
  let q := fun j => if j < s.levels then p.value.pages j else ⟨0,false⟩
  ⟨⟨d.value,b.value,q⟩,d.events ++ [.load,.load,.load,.store,.store,.store,.jump] ++
    p.events ++ [.load,.load,.store,.store,.jump] ++ Arithmetic.erase b.record ++
    [.load,.load,.load,.store,.store,.store,.jump]⟩

variable {s : Domain (Fin n)} {l : List (Inventory n)}

def Same (s : Domain (Fin n)) (p r : Lite.Row (Fin n) K) : Prop :=
  p.base = r.base ∧ p.source = r.source ∧
    ∀ j, (p.pages j).lit = (r.pages j).lit ∧
      ∀ i ∈ s.tile j, (p.pages j).data i = (r.pages j).data i

omit [Field K] [DecidableEq K] in
theorem same_read {p r : Lite.Row (Fin n) K} (g : s.Valid) (h : Same s p r) :
    Row.read s p = Row.read s r := by
  funext i
  unfold Row.read
  split
  next v => exact (h.2.2 _).2 i (s.tile_of g v)
  rw [h.1]

omit [Field K] [DecidableEq K] in
theorem same_bits {p r : Lite.Row (Fin n) K} (h : Same s p r) :
    p.bits = r.bits := by
  have e : (fun j => (p.pages j).lit) = (fun j => (r.pages j).lit) :=
    funext fun j => (h.2.2 j).1
  rw [Row.bits,Row.bits,h.2.1,e]

theorem pack_value (g : s.Valid) (h : Ordered s s.levels l) (x : Fin n → K) (old : Space n K) :
    Same s (pack s x old l).value (Row.pack (numericOrder n) s x).value := by
  obtain ⟨t,p,_⟩ := walk_ok (.direct x) old.table g.positive h
  simp only [pack,Row.pack,Row.loadPages_eq,t,(light_exact _ x).1]
  refine ⟨(clear_ok ..).1,rfl,?_⟩
  intro j
  by_cases hj : j < s.levels
  · simp only [if_pos hj,dif_pos hj]
    refine ⟨(p j hj).1,?_⟩
    intro i hi
    rw [Page.access hi]
    exact (p j hj).2 i hi
  simp only [if_neg hj,dif_neg hj]
  exact ⟨trivial,fun _ _ => trivial⟩

/-! The loop reserve pays for every explicit call, the initial allocation and the closing
test, including at zero dimension. -/

section

variable {s : Domain (Fin n)} {l : List (Inventory n)}

theorem pack_cost (g : s.Valid) (v : 0 < s.levels) (h : Ordered s s.levels l)
    (x : Fin n → K) (old : Space n K) :
    (pack s x old l).events.length + 9 ≤ (Row.pack (numericOrder n) s x).cost := by
  have a := (clear_ok s x old.raw).2
  have b := within (.direct x) old.table g.positive v h
  have e := (walk_ok (.direct x) old.table g.positive h).1
  simp only [pack,List.length_append,List.length_cons,List.length_nil,e,
    Arithmetic.erase,List.length_map,(light_exact _ x).2,Row.pack,Axis.length_eq,
    Fintype.card_fin]
  change _ ≤ n * 6 + 7 + _ + 5 + _ + 7
  change _ ≤ (Row.loadPages (numericOrder n) s x).cost at b
  change _ ≤ 3 + n * 6 at a
  omega

theorem row_ok (g : s.Valid) (v : 0 < s.levels) (h : Ordered s s.levels l)
    (x : Fin n → K) (old : Space n K) :
    let p := pack s x old l
    Row.read s p.value = x ∧ p.value.bits = (Row.ofRow s x).bits ∧
    p.events.length + 9 ≤ (Row.pack (numericOrder n) s x).cost := by
  have a := pack_value g h x old
  rw [Row.pack_eq g] at a
  exact ⟨(same_read g a).trans (Row.read_ok g x), same_bits a, pack_cost g v h x old⟩

end

/-! The zero multiplier returns a handle. Otherwise the implementation first writes the
scaled difference to a dense row. The subsequent source and page scans see this dense
row. -/

section

def diff (s : Domain (Fin n)) (p r : Lite.Row (Fin n) K) (z : K)
    (i : Fin n) : Evaluation K :=
  let y := (kernel (.paged s r)).value i
  let x := (kernel (.paged s p)).value i
  ⟨y.value - z*x.value,y.events ++ x.events ++ [.field,.field]⟩

omit [DecidableEq K] in
theorem diff_ok (s : Domain (Fin n)) (p r : Lite.Row (Fin n) K) (z : K)
    (tmp : Fin n → K) :
    (dense (diff s p r z) tmp).value = Row.read s r - z • Row.read s p ∧
    (dense (diff s p r z) tmp).events.length ≤ MM.loopCost n 14 := by
  apply dense_ok
  intro i
  obtain ⟨a,b⟩ := (kernel_ok (.paged s r)).2 i
  obtain ⟨u,v⟩ := (kernel_ok (.paged s p)).2 i
  simp only [diff,a,u,List.length_append,List.length_cons,List.length_nil]
  exact ⟨rfl,by omega⟩

def blendRows (s : Domain (Fin n)) (l : List (Inventory n)) (tmp : Fin n → K)
    (old : Space n K) (p r : Lite.Row (Fin n) K) (z : K) : Evaluation (Lite.Row (Fin n) K) :=
  if z = 0 then ⟨r,[.zero,.load,.store,.jump]⟩ else
    let t := dense (diff s p r z) tmp
    let b := pack s t.value old l
    ⟨b.value,[.zero] ++ t.events ++ [.load,.load,.load,.store,.store,.store,.jump] ++
      b.events ++ [.load,.store,.jump]⟩

theorem blend_ok {s : Domain (Fin n)} {l : List (Inventory n)} (g : s.Valid)
    (v : 0 < s.levels) (h : Ordered s s.levels l)
    (tmp : Fin n → K) (old : Space n K) (p r : Lite.Row (Fin n) K) (z : K) :
    let b := blendRows s l tmp old p r z
    let d := Row.blend (numericOrder n) s p r z
    Same s b.value d.value ∧ b.events.length ≤ d.cost := by
  by_cases e : z = 0
  · simp only [blendRows,Row.blend,if_pos e]
    exact ⟨⟨rfl,rfl,fun _ => ⟨rfl,fun _ _ => rfl⟩⟩,le_rfl⟩
  obtain ⟨a,c⟩ := diff_ok s p r z tmp
  simp only [blendRows,Row.blend,if_neg e,a,List.length_append,List.length_cons,
    List.length_nil,Axis.length_eq,Fintype.card_fin]
  refine ⟨pack_value g h _ old,?_⟩
  have t := pack_cost g v h (Row.read s r - z • Row.read s p) old
  change _ ≤ 3 + n * 17 at c
  change _ ≤ 1 + n * 17 + 7 + _ + 3
  omega

end

end
end FastLDMI.PageAudit
