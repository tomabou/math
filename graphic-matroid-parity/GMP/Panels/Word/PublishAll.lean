import GMP.Panels.Word.Directed
import GMP.Time.Search.Action

/-!
# Compiling oriented upper gates in a linear pass

The two pending lists are interleaved in predecessor order. Keeping
one cursor suffices to recover which of the two lists supplied the
next item. The high list advances exactly on a name match. No low
name can match, including after the high list has ended.
-/

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Climb

namespace Side

variable {g : Guide} {d : Plan} {b : Node n m → Bool}
  {u : ℕ} {i : ℕ} {l v a : List (Node n m)}


def matchTop (g : Guide) (u z : ℕ) := g.block u == z
def following (g : Guide) (u z : ℕ) :=
  if matchTop g u z then g.parent[z]?.getD 0 else u

def Turns (g : Guide) (d : Plan) (b : Node n m → Bool) : ℕ → List (Node n m) → Prop
  | _,[] => True
  | u,z::xs => (d.grow = true ∨ num z = d.tip ∨ b z = matchTop g u (num z)) ∧
    Turns g d b (following g u (num z)) xs

theorem Turns.grow (go : d.grow = true) (u : ℕ) (xs : List (Node n m)) :
    Turns g d b u xs := by
  induction xs generalizing u with
  | nil => exact True.intro
  | cons z xs ih => exact ⟨Or.inl go,ih _⟩

theorem Turns.tip (tip : num z = d.tip) (u : ℕ) : Turns g d b u [z] :=
  ⟨Or.inr (Or.inl tip),trivial⟩

theorem match_eq (m₀ : g.Models t) (x z : Node n m) (i : ℕ) :
    matchTop g (num (walk t x i)) (num z) = true ↔ z = name t x i := by
  rw [matchTop,beq_iff_eq,m₀.name_eq,Names.injective.eq_iff]
  exact eq_comm

theorem follow (h : g.Models t) (eq : z = name t x i) :
    following g (num (walk t x i)) (num z) = num (walk t x (i+1)) := by
  rw [following,ite_eq_left ((match_eq h x z i).mpr eq),eq]
  have e := h.parent_eq (walk t x i)
  rw [Guide.upNum,h.name_eq] at e
  exact e

end Side

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Climb

namespace Side

variable {g : Guide} {d : Plan} {b : Node n m → Bool}
  {u : ℕ} {i : ℕ} {l v a : List (Node n m)}


def Stack (t : State (Node n m) Bit) (x : Node n m) (f : Fork (Node n m))
    (i : ℕ) (l : List (Node n m)) :=
  (∀ z ∈ l, z ∈ pending t f.high) ∧ ∀ j (hj : j < l.length), l[j] = name t x (i+j)

theorem Stack.start (mt : Meet t x y f) : Stack t x f 0 (pending t f.high) :=
  ⟨fun _ hz => hz,fun j hj => by rw [zero_add]; exact mt.left.at_index _ hj⟩

theorem Stack.next (h : Stack t x f i (z::l)) : Stack t x f (i+1) l := by
  refine ⟨fun _ hz => h.1 _ (List.mem_cons_of_mem _ hz),?_⟩
  intro j hj
  have e := h.2 (j+1) (by simp [hj])
  rw [List.getElem_cons_succ,show i + (j+1) = i+1+j by omega] at e
  exact e

theorem Stack.take (h : Stack t x f i (z::l)) (ok : g.Models t)
    (next : Turns g d (highFlag f) (num (walk t x (i+1))) a) :
    Turns g d (highFlag f) (num (walk t x i)) (z::a) := by
  have top : z = name t x i := h.2 0 (by simp)
  have high := (mem_pending.mp (h.1 z List.mem_cons_self)).1
  rw [Turns,follow ok top]
  exact ⟨Or.inr (Or.inr ((flag_iff.mpr high).trans ((match_eq ok _ _ _).mpr top).symm)),next⟩

theorem low_step (mt : Meet t x y f) (ok : g.Models t) (hz : z ∈ pending t f.low)
    (next : Turns g d (highFlag f) (num (walk t x i)) a) :
    Turns g d (highFlag f) (num (walk t x i)) (z::a) := by
  obtain ⟨j,hj,v⟩ := mt.right.index hz
  have low : highFlag f z ≠ true := by
    intro yes
    exact mt.apart (mem_pending.mpr ⟨flag_iff.mp yes,(mem_pending.mp hz).2⟩) hz
  have off : matchTop g (num (walk t x i)) (num z) ≠ true :=
    fun h => mt.low j hj i (((match_eq ok _ _ _).mp h).symm.trans v)
  rw [Turns,following,ite_eq_right off]
  exact ⟨Or.inr (Or.inr ((Bool.eq_false_iff.mpr low).trans (Bool.eq_false_iff.mpr off).symm)),next⟩

end Side

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Climb

namespace Side

variable {g : Guide} {d : Plan} {b : Node n m → Bool}
  {u : ℕ} {i : ℕ} {l v a : List (Node n m)}


private theorem with_nil {X : Type} (l : List X) (c : X → X → Bool) :
    l.merge [] c = l := by cases l <;> simp

theorem turns_merge (mt : Meet t x y f) (ok : g.Models t)
    (cmp : Node n m → Node n m → Bool) (last : ∀ u, Turns g d (highFlag f) u a)
    (h : Stack t x f i l) (low : ∀ z ∈ v, z ∈ pending t f.low) :
    Turns g d (highFlag f) (num (walk t x i)) (l.merge v cmp ++ a) := by
  suffices ∀ N : ℕ, l.length+v.length ≤ N →
      Turns g d (highFlag f) (num (walk t x i)) (l.merge v cmp ++ a) from
    this _ le_rfl
  intro N
  induction N generalizing l v i with
  | zero =>
    intro le
    obtain ⟨rfl,rfl⟩ : l = [] ∧ v = [] := by simpa using le
    rw [List.nil_merge,List.nil_append]; exact last _
  | succ N ih =>
    intro lim
    cases l with
    | nil =>
      cases v with
      | nil => rw [List.nil_merge,List.nil_append]; exact last _
      | cons z v =>
        rw [List.nil_merge,List.cons_append]
        apply low_step mt ok (low _ List.mem_cons_self)
        simpa only [List.nil_merge] using ih (v := v) h (fun _ hz => low _ (List.mem_cons_of_mem _ hz))
          (by simp only [List.length_nil,List.length_cons] at *; omega)
    | cons z l =>
      cases v with
      | nil =>
        rw [with_nil,List.cons_append]
        apply h.take ok
        simpa only [with_nil] using ih h.next low
          (by simp only [List.length_nil,List.length_cons] at *; omega)
      | cons w v =>
        rw [List.merge]
        split
        · apply h.take ok
          apply ih h.next low
          simp only [List.length_cons] at *
          omega
        apply low_step mt ok (low _ List.mem_cons_self)
        exact ih h (fun _ hz => low _ (List.mem_cons_of_mem _ hz))
          (by simp only [List.length_cons] at *; omega)

end Side

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Climb

namespace Side

variable {g : Guide} {d : Plan} {b : Node n m → Bool}
  {u : ℕ} {i : ℕ} {l v a : List (Node n m)}


theorem action {D : Change.Plan} {live : Node n m → Bool}
    (step : Change.Action A s t k x y w D l live)
    (ok : g.Models t) (valid : Ordered.Input.valid A s t) :
    ∃ b, Scheme t w D.route b ∧ Turns g D.route b D.route.first l := by
  cases step with
  | discover h both =>
    have loc := (Change.bank A s).beforeChart.table _ ⟨Change.ready valid,valid.2.2.1.tracked.table⟩
    exact ⟨_,Scheme.discover h loc both,Turns.grow rfl _ _⟩
  | @reuse f scan found _ =>
    have mt := of_scan (Change.bank A s) scan found
    refine ⟨_,Scheme.reuse scan found,?_⟩
    have turn := turns_merge (d := joinPlan x y 0 0) (v := pending t f.low) (a := [])
      mt ok (earlier (config A s) t) (fun _ => trivial) (Stack.start mt) (fun _ hz => hz)
    rw [List.append_nil] at turn
    exact turn
  | insert scan found arm =>
    have mt := of_scan (Change.bank A s) scan found
    refine ⟨_,Scheme.insert scan found arm,?_⟩
    exact turns_merge mt ok (earlier (config A s) t) (Turns.tip rfl) (Stack.start mt)
      (fun _ hz => hz)

end Side

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Climb

namespace Side

variable {g : Guide} {d : Plan} {b : Node n m → Bool}
  {u : ℕ} {i : ℕ} {l v a : List (Node n m)}


/-- The high cursor moves to its old predecessor exactly when its
current block supplies the next arrival. A discovery and the final
tip ignore the orientation of the cursor. -/
abbrev Pick := (Plan × ℕ × ℕ) × Bool

def emit (z : Pick) : Run Cmd :=
  branch (ret z.2)
    (fun _ => branch (ret z.1.1.grow)
      (fun _ => Plan.emit z.1)
      (fun _ => branch (Cost.eq z.1.2.1 z.1.1.tip)
        (fun _ => Plan.emit z.1)
        (fun _ => ret (Cmd.upper z.1.2.1 z.1.1.second z.1.1.first z.1.2.2))))
    (fun _ => Plan.emit z.1)

theorem emit_checked : Expr Bit emit := by
  unfold emit Cmd.upper
  certify_cost [Plan.emit_checked]

theorem emit_spec (d : Plan) (v p : ℕ) (b : Bool) :
    (emit ((d,v,p),b)).1 = directed d v p b ∧
      (emit ((d,v,p),b)).2 ≤ 11 := by
  cases b <;> cases h : d.grow <;> by_cases e : v = d.tip <;>
    simp [emit,directed,Cost.branch,Cost.eq,ret,h,e,Plan.emit,Plan.command,Cost.bind,Cost.add,Cost.div]

end Side

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Climb

namespace Side

variable {g : Guide} {d : Plan} {b : Node n m → Bool}
  {u : ℕ} {i : ℕ} {l v a : List (Node n m)}


abbrev Build := ((Plan × Guide) × ℕ) × Array Cmd

def push (z : Roll.Item × Build) : Run Build :=
  let g := z.2.1.1.2
  let u := z.2.1.2
  let v := z.1.1
  Cost.bind (Cost.read g.parent v 0) fun p =>
  Cost.bind (Cost.read g.rep u 0) fun a =>
  Cost.bind (Cost.read g.label a 0) fun name =>
  Cost.bind (Cost.eq name v) fun high =>
  Cost.bind (branch (ret high) (fun _ => ret p) (fun _ => ret u)) fun next =>
  Cost.bind (emit ((z.2.1.1.1,v,p),high)) fun e =>
  Cost.frame Cost.appendCell ((z.2.1.1,next),z.2.2,e)

theorem checked_push : Checked Bit push := by
  certify_cost [emit_checked,Roll.append_checked]

def command (g : Guide) (d : Plan) (u z : ℕ) :=
  directed d z (g.parent[z]?.getD 0) (matchTop g u z)

theorem push_spec (d : Plan) (g : Guide) (u : ℕ) (a : Array Cmd) (z : Roll.Item) :
    (push (z,((d,g),u),a)).1 =
      (((d,g),following g u z.1),a.push (command g d u z.1)) ∧
    (push (z,((d,g),u),a)).2 ≤ 26 := by
  obtain ⟨out,fee⟩ := emit_spec d z.1 (g.parent[z.1]?.getD 0) (matchTop g u z.1)
  have e : (Cost.eq (g.label[g.rep[u]?.getD 0]?.getD 0) z.1).1 = matchTop g u z.1 := by
    apply Bool.eq_iff_iff.mpr
    rw [Cost.eq,decide_eq_true_iff,matchTop,beq_iff_eq]
    rfl
  simp only [push,Cost.read,Cost.bind,Cost.branch,ret,Cost.frame,Cost.appendCell,
    command,following]
  simp only [e,out]
  by_cases hi : matchTop g u z.1 = true
  · simp only [ite_eq_left hi,Cost.eq]
    exact ⟨trivial,by omega⟩
  simp only [ite_eq_right hi,Cost.eq]
  exact ⟨trivial,by omega⟩

end Side

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Climb

namespace Side

variable {g : Guide} {d : Plan} {b : Node n m → Bool}
  {u : ℕ} {i : ℕ} {l v a : List (Node n m)}


def line (d : Plan) (t : State (Node n m) Bit) (b : Node n m → Bool) (z : Node n m) :=
  directed d (num z) (num (t.parent z)) (b z)

theorem line_eq (source : d.grow = true ∨ num z = d.tip ∨
      g.parent[num z]?.getD 0 = num (t.parent z))
    (turn : d.grow = true ∨ num z = d.tip ∨ b z = matchTop g u (num z)) :
    command g d u (num z) = line d t b z := by
  unfold command line directed Plan.command
  by_cases tip : num z = d.tip
  · simp [tip]
  by_cases go : d.grow = true
  · simp [go]
  rw [(source.resolve_left go).resolve_left tip,(turn.resolve_left go).resolve_left tip]

theorem all (source : Roll.Sources t d l g.parent) (turns : Turns g d b u l)
    (lev : Node n m → ℕ) (live : Node n m → Bool) (c : Array Cmd) :
    let out := Each.applyAll push (l.map (Roll.mark lev live)) (((d,g),u),c)
    out.1.1.1 = (d,g) ∧ out.1.2 = (c.toList ++ l.map (line d t b)).toArray ∧
      out.2 ≤ 27*l.length := by
  induction l generalizing u c with
  | nil => simp [Each.applyAll,ret]
  | cons z l ih =>
    obtain ⟨turn,rest⟩ := turns
    have next : Roll.Sources t d l g.parent := fun _ hz => source _ (List.mem_cons_of_mem _ hz)
    have eq := line_eq (source z List.mem_cons_self) turn
    let j := Roll.mark lev live z
    obtain ⟨shape,cost⟩ := push_spec d g u c j
    obtain ⟨same,table,fee⟩ := ih next rest (c.push (command g d u (num z)))
    change (push (j,((d,g),u),c)).1 =
      (((d,g),following g u (num z)),c.push (command g d u (num z))) at shape
    unfold j at shape cost
    simp only [List.map_cons,Each.applyAll,Cost.bind,shape,same,table,Array.toList_push,
      List.append_assoc,List.singleton_append,List.length_cons]
    refine ⟨trivial,?_,by omega⟩
    rw [eq]

end Side

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Climb

namespace Side

variable {g : Guide} {d : Plan} {b : Node n m → Bool}
  {u : ℕ} {i : ℕ} {l v a : List (Node n m)}


def queue (d : Plan) (t : State (Node n m) Bit) (b : Node n m → Bool) (l : List (Node n m)) :
    Paths.Queue := (l.length,(l.map (line d t b)).toArray)

def build := Each.run push Roll.blank

theorem build_checked : Checked Bit build :=
  Each.checked (.pair .index (.pair .index .bit)) checked_push _

def compile (w : Plan × Guide × Roll.Data) : Run ((Guide × Roll.Data) × Paths.Queue) :=
  Cost.bind (Cost.extend w 0 ((0,0,0,0,0) : Cmd)) fun u =>
  Cost.bind (build (u.1.2.2,((u.1.1,u.1.2.1),u.1.1.first),u.2)) fun t =>
  Cost.bind (Cost.size t.2.2) fun N =>
  ret ((t.2.1.1.2,t.1),N,t.2.2)

theorem compile_checked : Checked Bit compile := by certify_cost [build_checked]

theorem compile_spec (source : Roll.Sources t d l g.parent) (turns : Turns g d b d.first l)
    (lev : Node n m → ℕ) (live : Node n m → Bool) :
    let r := Roll.encode lev live l
    (compile (d,g,r)).1 = ((g,r),queue d t b l) ∧ (compile (d,g,r)).2 ≤ 10+30*l.length := by
  obtain ⟨same,eq,cost⟩ := all source turns lev live #[]
  simp only [compile,Cost.extend,Cost.alloc,Cost.bind,Array.replicate_zero,Roll.encode,
    build,Each.run_eq,same,eq,List.nil_append,Cost.size,ret,
    List.size_toArray,List.length_map]
  exact ⟨rfl,by omega⟩

end Side

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Climb

namespace Side

variable {g : Guide} {d : Plan} {b : Node n m → Bool}
  {u : ℕ} {i : ℕ} {l v a : List (Node n m)}


theorem get_line (d : Plan) (t : State (Node n m) Bit) (b : Node n m → Bool)
    (hi : i < l.length) :
    Paths.get (queue d t b l) i = line d t b l[i] := by
  simp [Paths.get,queue,hi]

theorem get_dest (d : Plan) (t : State (Node n m) Bit) (b : Node n m → Bool)
    (hi : i < l.length) :
    (Paths.get (queue d t b l) i).dest = num l[i] :=
  (congrArg Cmd.dest (get_line d t b hi)).trans (directed_dest ..)

theorem printed {c : Config (Node n m)} {live : Node n m → Bool}
    (h : Roll.Roster c t w l live) (S : Scheme t w d b) :
    Printed t w (queue d t b l) := by
  have good (i : ℕ) (hi : i < l.length) :
      ∃ z ∈ labels w, z ∉ labels t ∧ Writes (labels t) (value t) (reading t)
        (Paths.get (queue d t b l) i) z (value w z) (reading w z) := by
    obtain ⟨lab,free⟩ := (h.exactNew _).mp (List.getElem_mem hi)
    rw [get_line d t b hi]
    exact ⟨_,mem_labels.mpr lab,by simp [free],S.update _ free lab⟩
  refine ⟨⟨?_,?_,by simp [queue],?_,?_,?_⟩,fun z hz => S.keep z (mem_labels.mp hz),?_⟩
  · exact fun x hx => mem_labels.mpr (S.diagram.mono _ (mem_labels.mp hx))
  · exact fun x hx => S.diagram.keep x (mem_labels.mp hx)
  · intro i hi
    obtain ⟨z,mbr,free,out⟩ := good _ hi
    exact ⟨z,mbr,free,out.toUses⟩
  · intro i j lt hj
    have lj : j < l.length := hj
    rw [get_dest d t b (lt.trans lj),get_dest d t b lj]
    exact fun eq => lt.ne (h.once.getElem_inj_iff.mp (Names.injective eq))
  · intro z hz free
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((h.exactNew _).mpr
      ⟨mem_labels.mp hz,Bool.eq_false_iff.mpr (fun e => free (mem_labels.mpr e))⟩)
    exact ⟨i,hi,get_dest d t b hi⟩
  intro i hi
  obtain ⟨z,mbr,_,out⟩ := good _ hi
  exact ⟨z,mbr,out⟩

end Side

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Climb

namespace Side

variable {g : Guide} {d : Plan} {b : Node n m → Bool}
  {u : ℕ} {i : ℕ} {l v a : List (Node n m)}


abbrev Tables := Guide × Timeline.Table × Paths

def publish (w : (Plan × Roll.Data) × Tables) : Run (Roll.Data × Tables) :=
  Cost.bind (Cost.frame compile (w.2.2,w.1.1,w.2.1,w.1.2)) fun z =>
  Cost.bind (Cost.frame Paths.run ((z.1.1,z.2.1),z.2.2,z.1.2)) fun u =>
  Cost.bind (Cost.frame Roll.register ((u.1.2.1,u.2.2),u.1.2.2,u.1.1)) fun v =>
  ret (v.2.1,v.1.1,v.2.2,v.1.2)

theorem publish_checked : Checked Bit publish := by
  certify_cost [compile_checked,Paths.run_checked,Roll.register_checked]

theorem publish_spec {D : Change.Plan} {live : Node n m → Bool} {slots : Timeline.Table}
    {r : Roll.Data} (step : Change.Action A s t k x y w D l live)
    (valid : Ordered.Input.valid A s t) (post : Forest w)
    (ok : g.Models t) (stored : Timeline.Stores slots t.vl) (img : Image p t V)
    (book : Named p t) (roll : r = Roll.encode ((config A s).height w) live l) :
    let out := publish ((D.route,r),g,slots,p)
    out.1.1 = r ∧ out.1.2.1 = g ∧
      Timeline.Stores out.1.2.2.1 w.vl ∧ (∃ U, Image out.1.2.2.2 w U) ∧
      Named out.1.2.2.2 w ∧
      out.2 + Timeline.amount out.1.2.2.1 ≤ 18 + 132*l.length + Timeline.amount slots := by
  subst r
  obtain ⟨b,scheme,turns⟩ := action step ok valid
  have roster := step.roster valid
  obtain ⟨cmd,cost⟩ := compile_spec (step.sources ok) turns ((config A s).height w) live
  obtain ⟨_,tape,val,names⟩ := (printed roster scheme).run post img book
  change (Paths.run (queue D.route t b l,p)).2 ≤ 1 + 21*l.length at tape
  obtain ⟨same,record,time⟩ := roster.slots (Change.ready valid) post stored
  simp only [publish,Cost.bind,Cost.frame,ret,cmd]
  exact ⟨same,trivial,record,val,names,by omega⟩

end Side

end GMP.Search.Routes
