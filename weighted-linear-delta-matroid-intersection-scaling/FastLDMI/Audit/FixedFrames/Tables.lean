import FastLDMI.Audit.FixedFrames.Shell

/-! Argument transfers, record writes, and the calls for constructing and
consuming a local table. The physical axis stays live across assembly.
In the sheet passed to scatter the right-nested six-tuple uses five
binary nodes. The words below write their two slots individually. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace FastLDMI.FixedFrames.ShellCode
open LDMI Blocking Blocking.Regions HI HI.Frozen MM Blocking.Emit
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K] {w m : ℕ}

def flags (a : Axis (V T I R)) (U : Finset R) (H : Finset (V T I R))
    (t : V T I R → Bool) : Report T I R K (Finset (V T I R) × List (V T I R)) :=
  let y := send (T:=T) (I:=I) (R:=R) (K:=K) (.flags a U H t)
  let b := send (T:=T) (I:=I) (R:=R) (K:=K) (.scanFlags a y.value)
  ⟨(bits y.value,b.value),direct [.arg .axis,.boolFalse,.arg .used,.arg .active,
    .arg .watch,.arg .flags] ++ y.tape ++ args [.axis,.flags] ++ b.tape ++
    puts [.flags,.blocks]⟩

theorem flags_ok (a : Axis (V T I R)) (U : Finset R) (H : Finset (V T I R))
    (t : V T I R → Bool) :
    (flags (K:=K) a U H t).result = Regions.blockList a U H t := by
  simp only [Report.result,flags,Regions.blockList,time_append, time_send, send_value, args, puts,
    time_direct, List.length_map, List.length_cons, List.length_nil]

def sheetPairWrites : List Port :=
  [.label,.words, .price,.rest, .out,.rest, .grade,.rest, .matrix,.rest]

def drawTable (axis : Axis (V T I R)) (e : V T I R ≃ Fin w)
    (Z : List (Card T I R K)) (bb : List (V T I R))
    (A : LDMI.Mat (V T I R) K) (D h : ℤ) (f : V T I R → ℤ) (x : V T I R)
    (C : Finset (V T I R)) (n : V T I R → ℕ) :
    Report T I R K (LocalTable T I R K Z.length) :=
  let l := send (T:=T) (I:=I) (R:=R) (K:=K) (.directory e Z)
  let v := send (T:=T) (I:=I) (R:=R) (K:=K) (.details e l.value D h f x C n)
  let p := send (T:=T) (I:=I) (R:=R) (K:=K) (.candidates Z bb v.value.out)
  let u := (A,D,v.value.out,v.value.price,v.value.label,v.value.words)
  let t := send (T:=T) (I:=I) (R:=R) (K:=K) (.matrix axis u p.value)
  ⟨⟨v.value,t.value.1,t.value.2⟩,
    args [.code,.cards] ++ l.tape ++
    args [.code,.image,.grade,.bias,.price,.tip,.active,.heights] ++ v.tape ++
    loads [.out] ++ args [.cards,.blocks,.out] ++ p.tape ++
    loads [.out,.price,.label,.words] ++ puts sheetPairWrites ++
    args [.sheet,.candidates] ++ t.tape ++ loads [.localMatrix,.rows] ++
    puts [.info,.localMatrix,.rows]⟩

theorem drawTable_ok (axis : Axis (V T I R)) (e : V T I R ≃ Fin w)
    (Z : List (Card T I R K)) (bb : List (V T I R))
    (A : LDMI.Mat (V T I R) K) (D h : ℤ) (f : V T I R → ℤ) (x : V T I R)
    (C : Finset (V T I R)) (n : V T I R → ℕ) :
    (drawTable axis e Z bb A D h f x C n).result = Regions.draw axis e Z bb A D h f x C n := by
  simp only [Report.result,drawTable,Regions.draw,sheetPairWrites,time_append, time_send, send_value, args, loads, puts,
    time_direct, List.length_map, List.length_cons, List.length_nil]

def buildArgs : List Port :=
  [.axis,.code,.origins,.blocks,.matrix,.grade,.bias,.price,.tip,.active,.heights,.packets]

def buildTable (axis : Axis (V T I R)) (e : V T I R ≃ Fin w)
    (ss bb : List (V T I R)) (A : LDMI.Mat (V T I R) K)
    (D h : ℤ) (f : V T I R → ℤ) (x : V T I R) (C : Finset (V T I R))
    (n : V T I R → ℕ) (L : V T I R → Packet T I R K) :
    Report T I R K (Σ k, LocalTable T I R K k) :=
  let z := send (T:=T) (I:=I) (R:=R) (K:=K) (.slots axis ss bb n L)
  let t := drawTable axis e z.value bb A D h f x C n
  let r := send (T:=T) (I:=I) (R:=R) (K:=K) (.package z.value t.value)
  ⟨r.value,args [.origins,.blocks,.heights,.packets] ++ z.tape ++
    (args [.code,.cards,.blocks,.matrix,.grade,.bias,.price,.tip,.active,.heights] ++
      t.tape ++ args [.cards,.table] ++ r.tape)⟩

theorem buildTable_ok (axis : Axis (V T I R)) (e : V T I R ≃ Fin w)
    (ss bb : List (V T I R)) (A : LDMI.Mat (V T I R) K)
    (D h : ℤ) (f : V T I R → ℤ) (x : V T I R) (C : Finset (V T I R))
    (n : V T I R → ℕ) (L : V T I R → Packet T I R K) :
    (buildTable axis e ss bb A D h f x C n L).result =
      Regions.build axis e ss bb A D h f x C n L := by
  simp only [Report.result,buildTable,Regions.build,Regions.assemble,Regions.collectTable,
    ← drawTable_ok,time_append, time_send, send_value, args,
    time_direct, List.length_map, List.length_cons, List.length_nil]

def useTable (e : V T I R ≃ Fin w) (l : LocalTable T I R K m) (k : ℕ) :
    Report T I R K (Packet T I R K) :=
  let i := send (T:=T) (I:=I) (R:=R) (K:=K) (.source l.info.source)
  let v := send (T:=T) (I:=I) (R:=R) (K:=K) (.solve e l i.value k)
  let p := send (T:=T) (I:=I) (R:=R) (K:=K) (.certify l.info v.value)
  ⟨p.value,loads [.info] ++ loads [.source] ++ args [.source] ++ i.tape ++
    loads [.localMatrix,.rows,.mate,.price,.member,.words] ++
    args [.code,.localMatrix,.rows,.mate,.price,.member,.words,.index,.quota] ++ v.tape ++
    loads [.mate,.exit,.out,.items] ++ args [.mate,.exit,.out,.items,.book] ++ p.tape⟩

theorem useTable_ok (e : V T I R ≃ Fin w) (l : LocalTable T I R K m) (k : ℕ) :
    (useTable e l k).result = Regions.sweep e l k := by
  simp only [Report.result,useTable,Regions.sweep,time_append, time_send, send_value, args, loads,
    time_direct, List.length_map, List.length_cons, List.length_nil]

def properShell (axis : Axis (V T I R)) (e : V T I R ≃ Fin w)
    (ss bb : List (V T I R)) (A : LDMI.Mat (V T I R) K)
    (τ h : ℤ) (f : V T I R → ℤ) (x : V T I R) (C : Finset (V T I R))
    (n : V T I R → ℕ) (L : V T I R → Packet T I R K) : Report T I R K (Packet T I R K) :=
  let z := buildTable axis e ss bb A (2*τ) h f x C n L
  let y := useTable e z.value.2 τ.toNat
  ⟨y.value,direct [.double τ] ++ args buildArgs ++ z.tape ++ loads [.length,.table] ++
    direct [.clip τ] ++ args [.code,.table,.quota] ++ y.tape⟩

theorem properShell_ok (axis : Axis (V T I R)) (e : V T I R ≃ Fin w)
    (ss bb : List (V T I R)) (A : LDMI.Mat (V T I R) K)
    (τ h : ℤ) (f : V T I R → ℤ) (x : V T I R) (C : Finset (V T I R))
    (n : V T I R → ℕ) (L : V T I R → Packet T I R K) :
    (properShell axis e ss bb A τ h f x C n L).result =
      Regions.proper axis e ss bb A τ h f x C n L := by
  conv_rhs =>
    unfold Regions.proper
    rw [← buildTable_ok]
  simp only [Report.result,properShell,← useTable_ok,
    buildArgs,time_append, args, loads,
    time_direct, List.length_map, List.length_cons, List.length_nil]

def atRoot (tt : Axis T) (ii : Axis I) (g : Seed) (goal d : ℕ)
    (s : LocalTable T I R K m) : Report T I R K (Regions.Solution T I) :=
  let v := send (T:=T) (I:=I) (R:=R) (K:=K) (.final g goal d s)
  let y := send (T:=T) (I:=I) (R:=R) (K:=K) (.decode tt ii s.info v.value)
  ⟨y.value,loads [.info] ++ loads [.localMatrix,.source,.member,.price,.mate] ++
    puts [.localMatrix,.source,.member,.price,.mate] ++
    args [.seed,.quota,.length,.data] ++ v.tape ++ loads [.info] ++
    args [.terms,.pairs,.info,.answer] ++ y.tape⟩

theorem atRoot_ok (tt : Axis T) (ii : Axis I) (g : Seed) (goal d : ℕ)
    (s : LocalTable T I R K m) :
    (atRoot tt ii g goal d s).result = Regions.resolve tt ii g goal d s := by
  simp only [Report.result,atRoot,Regions.resolve,time_append, time_send, send_value, args, loads, puts,
    time_direct, List.length_map, List.length_cons, List.length_nil]

end
end FastLDMI.FixedFrames.ShellCode
