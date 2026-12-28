import Tests.Nine
import Tests.QuotaRounds

/-!
# The first ordinary near table, already at an optimum

For the nine-vertex input the reverse scan fails its stopping test.
The table, fresh check and terminal search are all misses. The phase
uses the ordinary list branch at the exact square-root boundary.
-/

namespace Guide.Nine

open GMP GMP.Execution GMP.Outer GMP.FourStars.Calendar GMP.Search
open GMP.Search.Schedule GMP.Panels

set_option maxRecDepth 4096
set_option maxHeartbeats 550000

abbrev x : GMP.Input := (9,data)
abbrev start := board G J

theorem decreasing :
    (Screen.front.eval x).1 = ((x,#[false,false,true,true]),false) := by decide +kernel

theorem depth : Screen.totalDepth x 4 4 = 4 := by decide +kernel

theorem increasing : (Greedy.routine.run x).1 = start := by decide +kernel

theorem seed_cost : (Greedy.routine.run x).2 = 543 := by decide +kernel

theorem compressed : (Reduction.ArrayCode.compress x).1.2 = x := by decide +kernel

theorem config : configure 9 3 = ((3,1,3,false),221) := by decide +kernel

theorem phases : Outer.count 9 = (1,68) := by decide +kernel

def dispatch := (Screen.front.eval x).2 ++ [.assign,.guard]

/-- The same 599 events precede any continuation, called on the original input. -/
theorem through_screen (q : GraphicCode) :
    dispatch.length = 599 ∧
    (Screen.compile q).Executes x ((q.eval x).1,dispatch ++ (q.eval x).2) := by
  constructor
  · have bill := Screen.exact_price G
    have nr : (decode 4 #[false,false,true,true]).card = 2 := by decide
    have enc : GMP.encode G = x := encoded
    simp only [enc,decreasing,depth,nr] at bill
    rw [dispatch,List.length_append]
    exact bill
  · rw [Code.executes_iff,Screen.execution]
    simp only [decreasing,Bool.false_eq_true,ite_false,dispatch,List.append_assoc,
      List.cons_append,List.nil_append]

theorem ordinary : params 9 3 = (3,1,3,false) :=
  (configure_spec (by decide : 0 < 9) (by decide : 0 < 3)).1.symm.trans (congrArg Prod.fst config)

set_option exponentiation.threshold 2100 in
theorem adapted : Capped.params 9 3 = (3,1,3,false) := by
  have cap : Policy.limit 9 3 = 1 := by
    rw [← show (params 9 3).2.1 = Policy.limit 9 3 from rfl,ordinary]
  have plain : ¬Capped.third 9 3 := by rw [Capped.third,ordinary]; decide
  rw [Capped.params,Capped.limit,ite_eq_right plain,ordinary,cap]

theorem bound (r : ℕ) : Lower G.matrix J r := by
  have good := (G.maximum_iff_optimal J).mp optimal
  exact ⟨good.1, fun K gain => ((UMP.optimal_iff_no_gain good.1).mp good ⟨K,gain⟩).elim⟩

variable (p : Backend)

/-- The initial table falls short of its cap, its fresh probe misses,
and the unrestricted call stops. -/
structure Calls : Prop where
  table : (p.table.run ((3,1,3,false),start)).1 = (start,false)
  probe : (p.probe.run (3,start)).1 = (start,false)
  stop : (p.next.run start).1 = (start,true)

theorem misses {c : ℕ} {C : ℝ} (h : Capped.Laws p G c C) : Calls p := by
  have short : Short 9 1 := ⟨by decide,Nat.le_sqrt.mpr (by unfold Driver.dist; decide)⟩
  obtain ⟨o,law,res,_⟩ := h.table 1 J short lower
  have le := optimal.2 _ ((G.feasible_iff_independent _).mpr law.move.feasible)
  rw [law.move.count] at le
  have zero : o.entry.wins = 0 := by omega
  have stay := law.move
  rw [zero] at stay
  have flag : o.entry.full = false := by
    cases e : o.entry.full with
    | false => rfl
    | true =>
      have fill := law.reached e
      have pos := Capped.cap_pos short.2
      omega
  obtain ⟨same,test,_⟩ := h.probe 1 J short lower
  refine ⟨?_,Prod.ext same (Bool.eq_false_iff.mpr ?_),?_⟩
  · rw [← adapted]
    exact res.trans (by rw [← stay.zero,flag])
  · intro hit
    obtain ⟨K,g,_⟩ := test.mp hit
    exact (UMP.optimal_iff_no_gain lower.feasible).mp ((G.maximum_iff_optimal J).mp optimal) ⟨K,g⟩
  · obtain ⟨r,ok,ans,_⟩ := h.next _ (bound _)
    cases r with
    | none => exact ans
    | some K =>
      exact ((UMP.optimal_iff_no_gain lower.feasible).mp
        ((G.maximum_iff_optimal J).mp optimal) ⟨K,ok.1⟩).elim

def bill : ℕ :=
  (Greedy.routine.run x).2 + (p.table.run ((3,1,3,false),start)).2 +
  (p.probe.run (3,start)).2 + (p.next.run start).2 + 321

/-- No repeat of the table or the terminal call. The 321 operations
include counting layers, configuration, adaptation and loop control. -/
theorem reduced (h : Calls p) :
    reduceRun (Capped.wrap p) x = (GMP.mask J,bill p) := by
  have calls : NearCapacity.Series (Capped.wrap p) (params 9 (Driver.dist 1)) start start [] :=
    .done ((Capped.table_spec p 9 3 start rfl).1.trans (by rw [adapted]; exact h.table)) h.probe
  have seed : start.1.1 = 9 := rfl
  have phase0 := NearCapacity.Series.phase (i := 0) (by decide : 0 < 9) seed calls (by decide)
  have next : (Capped.wrap p).next = p.next := rfl
  have last : terminal (Capped.wrap p) start = (start,(p.next.run start).2 + 6) := by
    simp only [terminal,Cost.bind,seed,show fuel 9 = (5,3) by rfl,Cost.repeatUntil,
      Cost.untilFrom,next,h.stop,ite_true,Prod.mk.injEq,true_and]
    omega
  have table : ((Capped.wrap p).table.run ((3,1,3,false),start)).2 =
      (p.table.run ((3,1,3,false),start)).2 + 3 := by
    change 2 + (p.table.run ((3,1,3,false),start)).2 + 1 = _
    omega
  simp only [reduceRun,short,Cost.bind,increasing,seed,phases,Cost.loop,Cost.loopFrom,
    phase0,last,NearCapacity.Series.bill,List.sum_nil,List.length_nil,show Driver.dist 1 = 3 by rfl,
    config,ordinary,table,show (Capped.wrap p).probe = p.probe by rfl,Cost.ret,
    bill,Prod.mk.injEq,show start.2 = GMP.mask J by rfl,true_and]
  omega

/-- Provenance of the three round counts on the installed search:
freeze at k=1, rerun at k+1, then search unrestricted for 9/2 rounds. -/
theorem rounds :
    ([1,2,4] : List ℕ).sum = 7 ∧ ∀ k ∈ ([1,2,4] : List ℕ), Complete installed G J k := by
  have size : Schedule.Compact 9 4 := ⟨by decide,by decide,by decide,by decide⟩
  have ready : installed.Working (Amort.coefficient+1500000) G :=
    fun _ hs => ⟨_,Service.funded (Forge.works Amort.priced) size hs⟩
  exact ⟨rfl,fun _ _ => full _ ready size (bound _)⟩

theorem schedule :
    ∃ p : Backend, GMP.Solves (Capped.solver p) ∧
      (∃ a, p = Shelf.backend a installed.methods) ∧
      Calls p ∧ reduceRun (Capped.wrap p) x = (GMP.mask J,bill p) := by
  obtain ⟨a,_,_,pos,ok⟩ := Shelf.assemble Records.short_program Press.two_name_program
    Third.three_name_program Sunrise.plain_program Sunrise.packed_program
  have law := Shelf.implementation Search.U1.nonneg pos Search.U1.correct ok
  have calls := misses _ (law.2 9 4 (by decide) (by decide) (by decide) (by decide) G)
  exact ⟨_,Capped.solves law,⟨a,rfl⟩,calls,reduced _ calls⟩

open GMP.Reduction.ArrayCode

-- Auxiliary for collecting the terms outside the reduced call.
-- The proof of 'original' substitutes the exact result and bill.
private def charged (k : ℕ) :=
  Cost.bind (wrap (fun _ => Cost.bind (GMP.mask J,k) importBits) x) exportBits

/-- Reduction, relabelling and output recovery cost 3254 fixed-record
operations when they bracket the call returning this two-label mask. -/
theorem original (h : Calls p) :
    (Capped.solver p).run x = (GMP.mask J,3254 + bill p) := by
  have link : (Capped.solver p).run x = charged (bill p) := by
    simp only [Capped.solver,Outer.solver,Outer.reduced,publicSolver,importSolver,charged,
      wrap,Reduction.ArrayCode.finish,Cost.branch,Cost.bind,Cost.frame,compressed,reduced p h]
  have ne : (noSlots (compress x).1).1 = false := by decide +kernel
  have add (k : ℕ) : charged k = ((charged 0).1,(charged 0).2 + k) := by
    simp only [charged,wrap,Reduction.ArrayCode.finish,Cost.branch,Cost.bind,Cost.frame,ne,
      Bool.false_eq_true,ite_false,Prod.mk.injEq,true_and]
    omega
  rw [link,add,show charged 0 = (GMP.mask J,3254) by decide +kernel]

/-- One all-input continuation, with the exact screen prefix, actual mask
and fixed-record count. The scalar continuation has its own event log. -/
theorem witnessed :
    ∃ (p : Backend) (q : GraphicCode), GMP.FourStars.Uniform q ∧
      (∃ a, p = Shelf.backend a installed.methods) ∧ Calls p ∧
      erase (q.base.eval x) = (GMP.mask J,3254 + bill p) ∧
      dispatch.length = 599 ∧
      (Screen.compile q).Executes x (GMP.mask J,dispatch ++ (q.eval x).2) := by
  obtain ⟨p,solved,source,calls,_⟩ := schedule
  obtain ⟨q,all,same⟩ := GMP.FourStars.realize solved
  have cost := (same x).trans (original p calls)
  obtain ⟨_,_,law⟩ := q.scalar_spec
  have ans : (q.eval x).1 = GMP.mask J := (law x).1.trans (congrArg Prod.fst cost)
  obtain ⟨len,pass⟩ := through_screen q
  rw [ans] at pass
  exact ⟨p,q,all,source,calls,cost,len,pass⟩

open GMP.Search.Ordered.Input GMP.Search.Names

/-- The charged calls include the three stated passes. The first uses
the table's snapshotter. The others use the probe and terminal engine. -/
theorem covered {Z X Y : Type} (P : Plant Z X Y) (a : Shelf.Programs) :
    let p := Shelf.backend a P.methods
    (GMP.FourStars.Calendar.visit P G J 1).2 ≤ (p.table.run ((3,1,3,false),start)).2 ∧
    (GMP.FourStars.Calendar.visit P G J 2).2 ≤ (p.probe.run (3,start)).2 ∧
    (GMP.FourStars.Calendar.visit P G J 4).2 ≤ (p.next.run start).2 := by
  have dim : inputSizes ((board G J).1.1,(board G J).2.size) =
      ((2*4+9,dimensions G.matrix J),8) := by
    rw [dimensions_eq,board,GMP.size_mask]
    exact inputSizes_eq 9 4
  have snap : (GMP.FourStars.Calendar.visit P G J 1).2 ≤ (P.checkpoint (1,start)).2 := by
    simp only [start,GMP.FourStars.Calendar.visit,entry,Plant.checkpoint,
      Cost.size,Cost.bind,Cost.frame,dim]
    omega
  have run (k : ℕ) : (GMP.FourStars.Calendar.visit P G J k).2 ≤
      (P.engine.service.run (k,start)).2 := by
    simp only [start,GMP.FourStars.Calendar.visit,entry,Plant.engine,
      Search.Calls.Engine.service,Search.Calls.Engine.run,Cost.size,Cost.bind,Cost.frame,dim]
    omega
  refine ⟨snap.trans ?_,(run 2).trans ?_,(run 4).trans ?_⟩
  · simp only [Shelf.backend,Shelf.table,Shelf.begin,Plant.methods,Plant.freezeRun,
      Cost.div,Cost.bind,Cost.frame,show (3:ℕ)/2 = 1 from rfl,P.record_eq]
    omega
  · change _ ≤ ((Search.Calls.probeCode P.engine.service).run (Driver.dist 1,start)).2
    rw [Search.Calls.probe_eq]
    exact Nat.le_add_right _ _
  · change _ ≤ ((Search.Calls.nextCode P.engine.service).run start).2
    rw [Search.Calls.next_eq]
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

#print axioms covered
#print axioms witnessed
#print axioms rounds

end Guide.Nine
