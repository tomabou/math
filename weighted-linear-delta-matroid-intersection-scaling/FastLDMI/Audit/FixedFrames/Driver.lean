import FastLDMI.Audit.FixedFrames.Tables

/-! The shell list is processed in the computed order.  Every recursive step
receives the predecessor's updated roster and the remaining stamps. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace FastLDMI.FixedFrames.ShellCode
open LDMI Blocking Blocking.Regions HI HI.Frozen MM Blocking.Emit
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K] {w m : ℕ}

/-- `tip j` has three right tags. Write a tag and a payload at each node. -/
def tipOps : List (Act T I R) :=
  [.tagRight,.payload,.tagRight,.payload,.tagRight,.payload]

def oneShell (c : Config T I R K w) (s : Roster T I R K) (z : Stamp (V T I R)) :
    Report T I R K (Roster T I R K) :=
  let j := send (T:=T) (I:=I) (R:=R) (K:=K) (.locate c.reserve c.anchor z.cut)
  let x := tip (T:=T) (I:=I) j.value
  let τ := send (T:=T) (I:=I) (R:=R) (K:=K) (.ticks c.target c.list z x)
  let h := c.price x
  let b := flags (K:=K) c.axis c.used z.cut s.watch
  let y := properShell c.axis c.code [x] b.value.2 c.mat τ.value h c.price x
    b.value.1 s.maxSize s.packet
  let p := send (T:=T) (I:=I) (R:=R) (K:=K) (.commit c.axis s z.cut x y.value)
  ⟨p.value,loads [.reserve,.anchor,.cut] ++ args [.reserve,.anchor,.cut] ++ j.tape ++
    direct tipOps ++ loads [.length,.stamps] ++ args [.length,.stamps,.stamp,.tip] ++ τ.tape ++
    direct [.load .price,.readPrice x] ++ loads [.axis,.used,.cut,.watch] ++
    args [.axis,.used,.cut,.watch] ++ b.tape ++
    direct [.nil,.cons,.put .first,.put .rest] ++
    loads [.axis,.code,.blocks,.matrix,.price,.active,.heights,.packets] ++
    args buildArgs ++ y.tape ++ loads [.axis,.cut] ++
    args [.axis,.ledger,.cut,.tip,.packet] ++ p.tape⟩

theorem oneShell_ok (c : Config T I R K w) (s : Roster T I R K) (z : Stamp (V T I R)) :
    (oneShell c s z).result = Regions.doShell c s z := by
  simp only [Report.result,oneShell,Regions.doShell,← flags_ok (K:=K),← properShell_ok,
    buildArgs,tipOps,time_append, time_send, send_value, args, loads,
    time_direct, List.length_map, List.length_cons, List.length_nil]

def visit (c : Config T I R K w) :
    Roster T I R K → List (Stamp (V T I R)) → Report T I R K (Roster T I R K)
  | s, [] => ⟨s,direct [.load .todo,.caseList true] ++ puts [.ledger]⟩
  | s, z::Z =>
    let p := oneShell c s z
    let r := visit c p.value Z
    ⟨r.value,direct [.load .todo,.caseList false] ++ loads [.first,.rest] ++
      args [.cfg,.ledger,.stamp] ++ p.tape ++ args [.cfg,.ledger,.todo] ++ r.tape⟩

theorem visit_ok (c : Config T I R K w) (s : Roster T I R K) (Z : List (Stamp (V T I R))) :
    (visit c s Z).result = Regions.process c s Z := by
  induction Z generalizing s with
  | nil =>
    simp only [visit,Regions.process,Report.result,time_append,puts,time_direct,
      List.length_map,List.length_cons,List.length_nil]
  | cons z Z ih =>
    simp only [visit,Regions.process,← oneShell_ok,← ih,Report.result,time_append,
      loads,args,time_direct,List.length_map,List.length_cons,List.length_nil]

def initialPass (axis : Axis (V T I R)) (rr : Axis R) (j₀ : R)
    (F : Frozen T I R K) (d : ℕ) :
    Report T I R K ((V T I R ≃ Fin axis.len) × (V T I R → ℤ) × Roster T I R K) :=
  let r := send (T:=T) (I:=I) (R:=R) (K:=K) (.index axis)
  let v := send (T:=T) (I:=I) (R:=R) (K:=K) (.stages axis F.cuts)
  let p := send (T:=T) (I:=I) (R:=R) (K:=K) (.prices axis d F.p v.value.1)
  let c : Config T I R K axis.len :=
    ⟨axis,rr,r.value,j₀,F.A,F.used,v.value.1,p.value,d⟩
  let t := send (T:=T) (I:=I) (R:=R) (K:=K) (.initial axis d)
  let y := visit c t.value v.value.2
  ⟨(r.value,p.value,y.value),args [.axis] ++ r.tape ++ loads [.cuts] ++
    args [.axis,.cuts] ++ v.tape ++ loads [.price,.stamps] ++
    args [.axis,.length,.price,.stamps] ++ p.tape ++ loads [.matrix,.used,.stamps] ++
    puts [.axis,.reserve,.code,.anchor,.matrix,.used,.stamps,.price,.length] ++
    args [.axis,.length] ++ t.tape ++ loads [.todo] ++ args [.cfg,.ledger,.todo] ++
    y.tape ++ puts [.price,.ledger]⟩

theorem initialPass_ok (axis : Axis (V T I R)) (rr : Axis R) (j₀ : R)
    (F : Frozen T I R K) (d : ℕ) :
    (initialPass axis rr j₀ F d).result = Regions.settle axis rr j₀ F d := by
  simp only [Report.result,initialPass,Regions.settle,← visit_ok,time_append, time_send, send_value, args, loads, puts,
    time_direct, List.length_map, List.length_cons, List.length_nil]

def topTable (axis : Axis (V T I R)) (tt : Axis T) (e : V T I R ≃ Fin w)
    (j₀ : R) (F : Frozen T I R K) (d : ℕ) (price : V T I R → ℤ) (s : Roster T I R K) :
    Report T I R K (Σ k, LocalTable T I R K k) :=
  let H := send (T:=T) (I:=I) (R:=R) (K:=K) (.everywhere axis)
  let b := flags (K:=K) axis F.used H.value s.watch
  let p := send (T:=T) (I:=I) (R:=R) (K:=K) (.roots tt)
  let v := buildTable axis e p.value b.value.2 F.A (2*(d:ℤ)) 0 price (tip j₀)
    b.value.1 s.maxSize s.packet
  ⟨v.value,args [.axis] ++ H.tape ++ loads [.used,.watch] ++
    args [.axis,.used,.active,.watch] ++ b.tape ++ loads [.terms] ++ args [.terms] ++
    p.tape ++ loads [.blocks,.active] ++ loads [.matrix] ++
    direct [.signed d,.double d] ++ direct [.zero] ++ direct tipOps ++
    loads [.active] ++ loads [.heights,.packets] ++ args buildArgs ++ v.tape⟩

theorem topTable_ok (axis : Axis (V T I R)) (tt : Axis T) (e : V T I R ≃ Fin w)
    (j₀ : R) (F : Frozen T I R K) (d : ℕ) (price : V T I R → ℤ) (s : Roster T I R K) :
    (topTable axis tt e j₀ F d price s).result = Regions.rootTable axis tt e j₀ F d price s := by
  simp only [Report.result,topTable,Regions.rootTable,← flags_ok (K:=K),← buildTable_ok,
    buildArgs,tipOps,time_append, time_send, send_value, args, loads,
    time_direct, List.length_map, List.length_cons, List.length_nil]

def prepare (axis : Axis (V T I R)) (tt : Axis T) (rr : Axis R)
    (j₀ : R) (F : Frozen T I R K) (d : ℕ) :
    Report T I R K (Σ k, LocalTable T I R K k) :=
  let r := initialPass axis rr j₀ F d
  let v := topTable axis tt r.value.1 j₀ F d r.value.2.1 r.value.2.2
  ⟨v.value,args [.axis,.reserve,.anchor,.shell,.length] ++ r.tape ++
    loads [.code,.rest,.price,.ledger] ++
    args [.axis,.terms,.code,.anchor,.shell,.length,.price,.ledger] ++ v.tape⟩

theorem prepare_ok (axis : Axis (V T I R)) (tt : Axis T) (rr : Axis R)
    (j₀ : R) (F : Frozen T I R K) (d : ℕ) :
    (prepare axis tt rr j₀ F d).result = Regions.preprocess axis tt rr j₀ F d := by
  simp only [Report.result,prepare,Regions.preprocess,← initialPass_ok,← topTable_ok,
    time_append, args, loads,
    time_direct, List.length_map, List.length_cons, List.length_nil]

def run (axis : Axis (V T I R)) (tt : Axis T) (ii : Axis I) (rr : Axis R)
    (j₀ : R) (g : Seed) (goal d : ℕ) (F : Frozen T I R K) :
    Report T I R K (Regions.Solution T I) :=
  let y := prepare axis tt rr j₀ F d
  let z := atRoot tt ii g goal d y.value.2
  ⟨z.value,args [.axis,.terms,.reserve,.anchor,.shell,.length] ++ y.tape ++
    loads [.length,.table] ++ args [.terms,.pairs,.seed,.quota,.length,.table] ++ z.tape⟩

theorem run_ok (axis : Axis (V T I R)) (tt : Axis T) (ii : Axis I) (rr : Axis R)
    (j₀ : R) (g : Seed) (goal d : ℕ) (F : Frozen T I R K) :
    (run axis tt ii rr j₀ g goal d F).result = Regions.block axis tt ii rr j₀ g goal d F := by
  conv_rhs =>
    unfold Regions.block
    rw [← prepare_ok]
  simp only [Report.result,run,← atRoot_ok,time_append, args, loads,
    time_direct, List.length_map, List.length_cons, List.length_nil]

end
end FastLDMI.FixedFrames.ShellCode
