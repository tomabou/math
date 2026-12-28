import Tests.QuotaRounds

/-!
# Charging the nine synchronized visits inside the actual backend bill

Each term of the sum over the itinerary is charged once, in the call
whose length and board determine that term. Duplicate board and length
arguments remain separate occurrences in this sum.
-/

namespace GMP.FourStars.Calendar

open GMP.Outer GMP.Search GMP.Search.Ordered GMP.Search.Ordered.Input
open GMP.Search.Schedule GMP.Panels UMP UMP.HI

variable {Z X Y : Type} (P : Plant Z X Y)
  {s : Labels} {k : ℕ}

def cost (s : Labels) (k : ℕ) :=
  let z := visit P G s k
  (P.init (board G s)).2 + z.2 +
    (Names.canonical (2*21+31,z.1.2)).2 + (P.release.run z.1.1).2

def picture (s : Labels) (k : ℕ) :=
  Change.Core.snapshot (k,(P.release.run (visit P G s k).1.1).1.2)

theorem dimensions31 (s : Labels) :
    Names.inputSizes ((board G s).1.1,(board G s).2.size) =
      ((2*21+31,dimensions G.matrix s),8) := by
  rw [Names.dimensions_eq,board,GMP.size_mask]
  exact Names.inputSizes_eq 31 21

theorem checkpoint_price (s : Labels) (k : ℕ) :
    (P.checkpoint (k,board G s)).2 = cost P s k + 15 := by
  simp only [Plant.checkpoint,Cost.bind,Cost.size,Cost.frame,Cost.ret,dimensions31,
    cost,visit,entry]
  omega

theorem service_price (s : Labels) (k : ℕ) :
    (P.engine.service.run (k,board G s)).2 = cost P s k + 16 := by
  simp only [Plant.engine,Calls.Engine.service,Calls.Engine.run,Cost.bind,Cost.size,
    Cost.frame,Cost.ret,dimensions31,cost,visit,entry,Plant.finish]
  omega

theorem freeze_price (s : Labels) (k : ℕ) :
    (P.methods.freeze.run (k,board G s)).2 = cost P s k + (picture P s k).2 + 18 := by
  simp only [Plant.methods,Plant.freezeRun,Cost.bind,Cost.ret,P.record_eq,
    (P.checkpoint_spec G s k).1,checkpoint_price,Plant.output,picture,visit,entry]
  omega

theorem probe_price (s : Labels) (k : ℕ) :
    (P.methods.probe.run (Driver.dist k,board G s)).2 = cost P s (k+1) + 21 := by
  simp only [Plant.methods,Calls.probe_eq,service_price]

theorem terminal_price (miss : Complete P G s (31/2)) :
    (P.methods.next.run (board G s)).2 = cost P s (31/2) + 20 := by
  have flag : (P.engine.service.run (31/2,board G s)).1.2.2.1 = false := by
    rw [(P.engine.run_spec G s (31/2)).1]
    exact miss.1
  have vertex : (board G s).1.1 = 31 := rfl
  simp only [Plant.methods,Calls.next_eq,vertex,service_price,Calls.finish,
    Cost.branch,Cost.ret,flag,Bool.false_eq_true,ite_false]

theorem copy_price (a : Array ℕ) :
    (GMP.Panels.Kernel.duplicate 0 a).2 = 5 + 8*a.size := by
  let g := fun i => Cost.read a i 0
  have sweep (n i : ℕ) (b : Array ℕ) :
      (Cost.loopFrom (Shell.fillCell g) n i b).2 = 5*n + 1 := by
    induction n generalizing i b with
    | zero => rfl
    | succ n ih =>
      simp only [Cost.loopFrom,ih]
      simp only [Shell.fillCell,g,Cost.bind,Cost.read,Cost.write]
      omega
  simp only [GMP.Panels.Kernel.duplicate,Cost.bind,Cost.size,Shell.fill,Cost.alloc,Cost.loop]
  rw [sweep]
  omega

theorem delivery_price (s : Labels) (r : Params) (a : Frozen.Archive) :
    (Shelf.preserve ((r,Shelf.epsilon r),board G s,a)).2 = 677 := by
  change (GMP.Panels.Kernel.duplicate 0 (GMP.encode G).2).2 = _
  rw [copy_price,GMP.Reduction.ArrayCode.encode_size]

theorem dispatch_price (a : Shelf.Programs) (r : Params) (tag : r.2.2.1 = 2)
    (s : Labels) (u : Frozen.Archive) :
    (a.dispatch (Shelf.argument G s u r)).2 = (a.third.run (Shelf.argument G s u r)).2 + 6 := by
  simp only [Shelf.Programs.dispatch,Shelf.argument,Cost.branch,Cost.eq,tag]
  simp
  omega

def panel (a : Shelf.Programs) (r : Params) (s : Labels) (k : ℕ) :=
  let pic := picture P s k
  pic.2 + (a.third.run (Shelf.argument G s pic.1 r)).2

theorem table_price (a : Shelf.Programs) (r : Params) (len : r.1 = Driver.dist k)
    (tag : r.2.2.1 = 2)
    (same : (P.methods.freeze.run (k,board G s)).1.1 = board G s) :
    ((Shelf.backend a P.methods).table.run (r,board G s)).2 =
      cost P s k + panel P a r s k + 707 := by
  have shot : (P.methods.freeze.run (k,board G s)).1 = (board G s,(picture P s k).1) := by
    refine Prod.ext same ?_
    simp only [Plant.methods,Plant.freezeRun,Cost.bind,Cost.ret,P.record_eq,
      (P.checkpoint_spec G s k).1,Plant.output,picture,visit,entry]
  simp only [Shelf.backend,Shelf.table,Cost.bind,Shelf.begin_spec P.methods.freeze len shot,
    freeze_price,(Shelf.preserve_spec (G := G) (s := s) (a := (picture P s k).1) r).1,
    delivery_price,Shelf.enter,dispatch_price a r tag,panel]
  omega

theorem tag3 : (Capped.params 31 3).2.2.1 = 2 := by
  change (Outer.params 31 3).2.2.1 = 2
  rw [← (Outer.configure_spec (by decide : 0 < 31) (by decide : 0 < 3)).1,
    Quota.configure_at (ℓ := 3) le_rfl (by decide)]

/-- Snapshot and J3 program for each of the six tables.
    The 84 endpoint cells are duplicated outside this term. -/
def panels (a : Shelf.Programs) (I J K : Labels) :=
  let at5 := fun T => panel P a (Capped.params 31 5) T 2
  panel P a (Capped.params 31 3) (stage 0) 1 +
    at5 (stage 0) + at5 I + at5 J + at5 K + at5 (stage 4)

/-- A fresh initialization, visits, tag conversion and release on every call. -/
def sessions (I J K : Labels) :=
  ((itinerary I J K).map fun z => cost P z.2 z.1).sum

variable {I J K : Labels}

theorem total (a : Shelf.Programs) {C : ℕ} (all : P.Working C G)
    (path : CallPath (Shelf.backend a P.methods) I J K) :
    calls (Shelf.backend a P.methods) I J K =
      4304 + sessions P I J K + panels P a I J K := by
  have keep (s : Labels) (k : ℕ) (h : Lower G.matrix s (Driver.dist k)) :=
    ((all.correct size).freeze k s h).1
  have lo : Lower G.matrix (stage 0) (Driver.dist 1) :=
    ⟨lower_five.feasible,fun x h => (by decide : Driver.dist 1 ≤ 5).trans (lower_five.length x h)⟩
  have first := table_price P a _ rfl tag3 (keep _ _ lo)
  have at5 (T : Labels) (h : Lower G.matrix T 5) :=
    table_price P a (Capped.params 31 5) rfl Quota.third (keep T 2 h)
  have probe3 : ((Shelf.backend a P.methods).probe.run (3,board G (stage 0))).2 =
      cost P (stage 0) 2 + 21 := probe_price P _ 1
  have probe5 : ((Shelf.backend a P.methods).probe.run (5,board G (stage 4))).2 =
      cost P (stage 4) 3 + 21 := probe_price P _ 2
  have last : ((Shelf.backend a P.methods).next.run (board G (stage 4))).2 =
      cost P (stage 4) (31/2) + 20 :=
    terminal_price P (full P all size (maximal_lower _))
  unfold calls
  dsimp only
  rw [first,at5 (stage 0) lower_five,at5 I (path.one.lower lower_five),
      at5 J (path.two.lower lower_five),at5 K (path.three.lower lower_five),
      at5 (stage 4) (maximal_lower _),probe3,probe5,last]
  simp only [panels,sessions,itinerary,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

end GMP.FourStars.Calendar

namespace GMP.FourStars

open Calendar GMP.Panels GMP.Outer GMP.Execution

/-- One execution witnesses both the original nine terms and their
    decomposition into initialization, 31 complete double scans,
    canonicalization, release, the six snapshots and the six J3 bodies.
    The scalar screen prefix remains separate from this fixed-record bill. -/
theorem synchronized :
    ∃ (p : Backend) (q : GraphicCode) (w : ℕ), 0 < w ∧
      GMP.Solves (Capped.solver p) ∧ Uniform q ∧
      (∀ x, erase (q.base.eval x) = (Capped.solver p).run x ∧
        (q.eval x).2.length ≤ w*(q.base.eval x).2.length) ∧
      let x : GMP.Input := (31,data)
      ∃ I J K : Labels, CallPath p I J K ∧
      (itinerary I J K).length = 9 ∧ ((itinerary I J K).map Prod.fst).sum = 31 ∧
      (∀ z ∈ itinerary I J K, Complete installed G z.2 z.1) ∧
      ∃ a, p = Shelf.backend a installed.methods ∧
      calls p I J K = 4304 + sessions installed I J K + panels installed a I J K ∧
      ∃ es, (Screen.compile q).Executes x (GMP.mask (stage 4),es) ∧
        es = ((Screen.front.eval x).2 ++ [.assign,.guard]) ++ (q.eval x).2 ∧
        let B := 23749 + sessions installed I J K + panels installed a I J K
        erase (q.base.eval x) = (GMP.mask (stage 4),B) ∧
        3094 + B ≤ es.length ∧ es.length ≤ 3094 + w*B := by
  obtain ⟨p,q,w,pos,solved,uses,all,same,I,J,K,path,es,ran,split,eq,lo,hi⟩ := tally
  obtain ⟨⟨a,how⟩,nine,days,full⟩ := path.rounds uses
  have bill : calls p I J K = 4304 + sessions installed I J K + panels installed a I J K := by
    rw [how] at path ⊢
    exact total installed a ready path
  have price : 19445 + calls p I J K = 23749 + sessions installed I J K + panels installed a I J K := by
    rw [bill,← Nat.add_assoc,← Nat.add_assoc]
  refine ⟨p,q,w,pos,solved,all,same,I,J,K,path,nine,days,full,a,how,bill,es,ran,split,?_⟩
  dsimp only
  rw [← price]
  exact ⟨eq,lo,hi⟩

#print axioms synchronized

end GMP.FourStars
