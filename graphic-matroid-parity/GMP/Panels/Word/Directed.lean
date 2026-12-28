import GMP.Time.Search.Images
import GMP.Time.Search.GrowImage
import GMP.Time.Search.JoinImage

/-!
# Ordered witnesses for the three-input path tape

A code is a sequence of real line labels in the order of one designated
endpoint. Insertion of a dummy pair leaves this sequence unchanged.
A Join uses the path of the opposite arm followed by the reverse of the
remaining suffix on the chosen arm. The XOR semantics is preserved.
-/

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}


/-- One real endpoint per pair, in order along the path. Dummy
splices contribute no symbol. -/
def letter : Node n m → Option ℕ
  | .inl (i,false) => some i.val
  | _ => none

def word (v : List (Node n m)) := v.filterMap letter

@[simp] theorem word_append (a b : List (Node n m)) :
    word (a ++ b) = word a ++ word b := by simp [word]

@[simp] theorem word_reverse (a : List (Node n m)) :
    word a.reverse = (word a).reverse := by simp [word]

theorem word_short (v : List (Node n m)) : (word v).length ≤ v.length :=
  List.length_filterMap_le ..

theorem word_blank (h : (config A s).real x = false) : letter x = none := by
  rcases x with ⟨i,b⟩|x
  · cases h
  rfl

theorem word_splice {d : Step2 (Node n m)} (h : (config A s).Splice t d) :
    word [d.bud,d.tip] = [] := by
  simp [word,word_blank h.bud,word_blank h.tip]

theorem word_keep {d : Step2 (Node n m)}
    (h : (config A s).Splice t d) (lab : t.labeled x = true) :
    word ((t.pivot d).path x) = word (t.path x) := by
  simp only [State.pivot,State.liftPath,ite_eq_right (h.fresh _ lab).2]
  split
  · next hit =>
    rw [Path.splice,word_append,word_append,word_splice h,List.append_nil,
      ← word_append,← h.meet _ lab hit]
  rfl

theorem word_tip {d : Step2 (Node n m)} (h : (config A s).Splice t d) :
    word ((t.pivot d).path d.tip) = word (t.path d.c) := by
  simp only [State.pivot,State.liftPath,ite_true,word_append,word_splice h,List.append_nil]

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}


def opposite (f : Fork (Node n m)) (x y z : Node n m) :=
  chosen f y x z

def graft (a b r : List ℕ) := a ++ (b.drop r.length).reverse

theorem word_arms (px : word (w.path x) = word (t.path x))
    (py : word (w.path y) = word (t.path y))
    (tail : suffix (w.path (chosen f x y z)) z = suffix (t.path (chosen f x y z)) z)
    (pre : ∃ b, t.path (chosen f x y z) = t.path (t.parent z) ++ z :: b ∧
      z ∉ t.path (t.parent z)) :
    word (w.armsPath f x y z) =
      graft (word (t.path (opposite f x y z))) (word (t.path (chosen f x y z)))
        (word (t.path (t.parent z))) := by
  obtain ⟨b,eq,fresh⟩ := pre
  have arm : w.armsPath f x y z =
      w.path (opposite f x y z) ++ (z :: suffix (w.path (chosen f x y z)) z).reverse := by
    unfold State.armsPath opposite chosen
    split <;> simp [Path.upper,Path.turn,suffix]
  have copy : word (w.path (opposite f x y z)) = word (t.path (opposite f x y z)) := by
    unfold opposite chosen; split <;> assumption
  rw [arm,word_append,word_reverse,copy,tail,eq,suffix_split fresh,graft,word_append,
      List.drop_left]

theorem word_reuse (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (arr : arrivals t f z) :
    word (((config A s).reuse t k x y f).path z) =
      graft (word (t.path (opposite f x y z))) (word (t.path (chosen f x y z)))
        (word (t.path (t.parent z))) := by
  have mem : z ∈ t.batch (config A s) f := State.batch_mem.mpr arr
  simp only [Config.reuse,State.join,State.install,ite_eq_left mem]
  exact word_arms rfl rfl rfl (path_prefix scan found arr)

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

theorem word_insert {g : Node n m} (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (new : (config A s).NewArm t f g) (arr : arrivals t f z) :
    word (((config A s).insertArm t k x y f ((config A s).step t f g)).path z) =
      graft (word (t.path (opposite f x y z))) (word (t.path (chosen f x y z)))
        (word (t.path (t.parent z))) := by
  have prior := path_prefix scan found arr
  have bank : (config A s).Bank := Reverse.setup_bank (Nat.le_add_right _ _)
  have route := (scan.found bank found).1
  obtain ⟨_,_,_,cursor,_,_,_,_,high,low,_⟩ := scan
  have core := bank.beforeChart.core _ cursor.good
  have space := bank.beforeChart.space _ cursor.good
  let d := (config A s).step t f g
  have hx : t.labeled x = true := (core.ord.slots _ _ _ high).1
  have hy : t.labeled y = true := (core.ord.slots _ _ _ low).1
  have hz : d.old z := space.old (.inr (route.known _ (f.contains _ arr.1)))
  have mem : z ∈ (t.pivot d).batch (config A s) f := State.batch_mem.mpr
    ⟨arr.1,by simp [State.pivot,arr.2,hz.2]⟩
  have l : t.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
  have path := (State.install_new (s := t.pivot d) (c := config A s) (paths := (t.pivot d).armsPath f x y)
    (ret := some (d.g,d.bud)) mem).1
  exact (congrArg word path).trans <|
    word_arms (word_keep new.splice hx) (word_keep new.splice hy)
      (new.tail space route arr l) prior
end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}


abbrev Words := ℕ → List ℕ

def joinWords (W : Words) (g : Gate) : List ℕ := graft (W g.1) (W g.2.1) (W g.2.2)

theorem joinWords_congr {X Y : Words} {g : Gate} {u : ℕ}
    (early : Tape.earlier u g) (eq : ∀ i < u, X i = Y i) :
    joinWords X g = joinWords Y g := by
  rw [joinWords,joinWords,eq _ early.1,eq _ early.2.1,eq _ early.2.2]

structure Text (m N : ℕ) (b : Book) (W : Words) : Prop where
  empty : W 0 = []
  label : ∀ i : Fin m, W (i.val + 1) = [i.val]
  gate : ∀ i < b.used, W (m + 1 + i) = joinWords W (Tape.gate b.gates i)
  bound : ∀ i < b.next, (W i).length ≤ N

structure Indexed (p : Paths) (S : Finset (Node n m)) (W : Words)
    (f : Node n m → List ℕ) : Prop extends Text m (Tree.capacity n m) p.1 W where
  atLabel : ∀ x ∈ S, W (Paths.ref p.2 (num x)) = f x

def Named (p : Paths) (t : State (Node n m) Bit) :=
  ∃ W, Indexed p (labels t) W (fun x => word (t.path x))

def seedWords (i : ℕ) := if i = 0 then [] else [i-1]

theorem initial_named : Named (Paths.start (m,Tree.capacity n m)).1 (initial A s) := by
  refine ⟨seedWords,⟨⟨rfl,fun i => by simp [seedWords],?_,?_⟩,?_⟩⟩
  · intro i hi
    exact (Nat.not_lt_zero _ hi).elim
  · intro i _
    unfold Tree.capacity seedWords
    split <;> simp
  intro x hx
  have lab := mem_labels.mp hx
  simp only [initial,Config.start,decide_eq_true_eq] at lab
  have blank := word_blank (A := A) (s := s) (Reverse.root_side lab).2
  simp [Paths.start_val,Paths.ref,initial,Config.start,word,blank,lab,Names.bound,seedWords]

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}


theorem Text.put {N : ℕ} {b : Book} {e : Gate} {W : Words}
    (h : Text m N b W) (current : b.Good V) (space : b.used < b.gates.size)
    (early : Tape.earlier b.next e) {v : List ℕ}
    (eq : joinWords W e = v) (short : v.length ≤ N) :
    Text m N (b.put e) (Function.update W b.next v) := by
  let W' := Function.update W b.next v
  have old : ∀ i < b.next, W' i = W i :=
    fun _ hi => Function.update_of_ne hi.ne _ _
  have new : W' b.next = v := Function.update_self ..
  have ref : b.next = m+1+b.used := by rw [Book.next,current.labels]
  change Text m N (b.put e) W'
  refine ⟨(old _ (by omega)).trans h.empty,fun i => (old _ (by omega)).trans (h.label i),?_,?_⟩
  · intro i hi
    rw [Book.put_used] at hi
    rw [Book.put_gate b e i space]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · have prior := current.valid.acyclic i (lt.trans space)
      rw [ite_eq_right lt.ne,old _ (by omega),h.gate _ lt]
      exact joinWords_congr prior (fun j hj => (old _ (by omega)).symm)
    rw [ite_eq_left rfl,← ref,new,joinWords_congr early old,eq]
  intro i hi
  rw [Book.put_next] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
  · rw [old _ lt]
    exact h.bound _ lt
  rw [new]
  exact short

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Paths

variable {D S : Finset (Node n m)} {L R : Node n m → UMP.Selection m}
  {U H : Node n m → List ℕ} {W : Words} {e : Cmd} {v : List ℕ}
  {Z : UMP.Selection m}


structure Writes (S : Finset (Node n m)) (L : Node n m → UMP.Selection m)
    (U : Node n m → List ℕ) (e : Cmd)
    (z : Node n m) (Z : UMP.Selection m) (v : List ℕ) : Prop extends Uses S L e z Z where
  text : ∀ ⦃p V D R W H⦄, Data p V D R → Indexed p D W H → S ⊆ D →
    (∀ x ∈ S, H x = U x) → joinWords W (args p.2 e) = v

theorem Writes.copy (hx : x ∈ S) :
    Writes S L U (Cmd.copy (num z) (num x)) z (L x) (U x) := by
  refine ⟨Uses.copy hx,?_⟩
  intro p V D R W H d h sub eq
  simp [args,Cmd.copy,Cmd.left,Cmd.right,Cmd.via,Cmd.leaf,d.null,
    joinWords,graft,h.atLabel x (sub hx),eq x hx,h.empty]

theorem Writes.pair (hx : x ∈ S) (i : Fin m) :
    Writes S L U (Cmd.pair (num z) (num x) (i.val+1)) z (L x ∆ {i}) (U x ++ [i.val]) := by
  refine ⟨Uses.pair hx i,?_⟩
  intro p V D R W H d h sub eq
  simp [args,Cmd.pair,Cmd.left,Cmd.right,Cmd.via,Cmd.leaf,d.null,
    joinWords,graft,h.atLabel x (sub hx),eq x hx,h.empty,h.label]

theorem Writes.upper (hx : x ∈ S) (hy : y ∈ S) (hr : r ∈ S) :
    Writes S L U (Cmd.upper (num z) (num x) (num y) (num r)) z
      ((L x ∆ L y) ∆ L r) (graft (U x) (U y) (U r)) := by
  refine ⟨Uses.upper hx hy hr,?_⟩
  intro p V D R W H d h sub eq
  simp only [args,Cmd.upper,Cmd.left,Cmd.right,Cmd.via,Cmd.leaf,(positive y).ne',ite_false,
    joinWords,h.atLabel x (sub hx),h.atLabel y (sub hy),h.atLabel r (sub hr),
    eq x hx,eq y hy,eq r hr]

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Paths

variable {D S : Finset (Node n m)} {L R : Node n m → UMP.Selection m}
  {U H : Node n m → List ℕ} {W : Words} {e : Cmd} {v : List ℕ}
  {Z : UMP.Selection m}


theorem Indexed.issue (h : Indexed p D W H) (d : Data p V D R)
    (sub : S ⊆ D) (keep : ∀ x ∈ S, R x = L x) (copy : ∀ x ∈ S, H x = U x)
    (good : Writes S L U e z (R z) (H z)) (short : (H z).length ≤ Tree.capacity n m) :
    Indexed (Paths.issue (p,e)).1 (insert z D)
      (Function.update W p.1.next (H z)) H := by
  have early := (good.valid d sub keep).1
  have value := good.text d h sub copy
  rw [issue_val]
  refine ⟨h.toText.put d.book d.space early value short,?_⟩
  have addr : e.dest < p.2.size := by rw [good.dest,d.size]; exact bound _
  intro x hx
  simp only [install_ref p e addr,good.dest,Names.injective.eq_iff]
  split
  · next eq => rw [Function.update_self,eq]
  · next ne =>
    have old := (Finset.mem_insert.mp hx).resolve_left ne
    rw [Function.update_of_ne (d.ready _ old).ne,h.atLabel x old]

theorem Indexed.rename (h : Indexed p S W U) (eq : ∀ x ∈ S, H x = U x) :
    Indexed p S W H := {h with atLabel := fun x hx => (h.atLabel _ hx).trans (eq x hx).symm}

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}

open Paths

variable {D S : Finset (Node n m)} {L R : Node n m → UMP.Selection m}
  {U H : Node n m → List ℕ} {W : Words} {e : Cmd} {v : List ℕ}
  {Z : UMP.Selection m}


def reading (t : State (Node n m) Bit) (x : Node n m) := word (t.path x)

structure Printed (t w : State (Node n m) Bit) (q : Paths.Queue) : Prop where
  valid : Requests (labels t) (labels w) (value t) (value w) q
  keep : ∀ x ∈ labels t, reading w x = reading t x
  good : ∀ i < q.1, ∃ z ∈ labels w, Writes (labels t) (value t) (reading t)
    (get q i) z (value w z) (reading w z)

theorem Printed.before (h : Printed t w q) (ok : Forest w) (d : Image p t V)
    (init : Named p t) (k : ℕ) (hk : k ≤ q.1) :
    ∃ W, Indexed (Cost.loop k Paths.step (q,p)).1.2 (through (labels t) q k) W (reading w) := by
  induction k with
  | zero =>
    obtain ⟨W,word⟩ := init
    have first : through (labels t) q 0 = labels t := by ext; simp [mem_through]
    rw [first]
    exact ⟨W,word.rename h.keep⟩
  | succ k ih =>
    obtain ⟨W,a⟩ := ih (by omega)
    obtain ⟨same,_,V',b⟩ := h.valid.before d k (by omega)
    let v := (Cost.loop k Paths.step (q,p)).1.2
    obtain ⟨z,hz,new⟩ := h.good k hk
    have sub : labels t ⊆ through (labels t) q k := Finset.subset_union_left
    have len : (reading w z).length ≤ Tree.capacity n m := by
      have size := (ok.simple _ (mem_labels.mp hz)).length_le_card
      rw [Names.width] at size
      exact (word_short _).trans (by unfold Tree.capacity; omega)
    have next := a.issue b sub h.valid.keep h.keep new len
    rw [Cost.loop_succ]
    have state : (Cost.loop k Paths.step (q,p)).1 = (q,v) := Prod.ext same rfl
    dsimp only
    rw [state,step_val,through_succ new.dest]
    exact ⟨_,next⟩

theorem Printed.run (h : Printed t w q) (ok : Forest w) (d : Image p t V)
    (init : Named p t) :
    (Paths.run (q,p)).1.1 = q ∧ (Paths.run (q,p)).2 ≤ 1+21*q.1 ∧
      (∃ U, Image (Paths.run (q,p)).1.2 w U) ∧ Named (Paths.run (q,p)).1.2 w := by
  obtain ⟨same,cost,image⟩ := Paths.run_spec h.valid d
  have names := h.before ok d init q.1 le_rfl
  rw [h.valid.done] at names
  exact ⟨same,cost,image,names⟩

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}


theorem Writes.discover (h : Physical.Discovery (config A s) t k x y)
    (both : Bool) (hz : t.labeled z = false)
    (lab : ((config A s).discover t k x y both).labeled z = true) :
    Writes (labels t) (value t) (reading t)
      ((growPlan A s t x y both).command (num z) (num (t.parent z))) z
      (value ((config A s).discover t k x y both) z)
      (reading ((config A s).discover t k x y both) z) := by
  obtain ⟨_,slot⟩ := h.slot
  have lx : t.labeled x = true := (h.core.ord.slots _ _ _ slot).1
  rcases y with ⟨i,b⟩|r
  case inr => cases h.real
  let y : Node n m := .inl (i,b)
  let c := config A s
  let d := c.make t x y (c.pair y)
  have first : num y = num (n := n) (.inl (i,b)) := rfl
  have pair : c.mate y ≠ y := by cases b <;> simp [c,y,config,Reverse.setup]
  have no : d.tip ≠ y := by simp [d,c,y,Config.make,config,Reverse.setup]
  have none : d.tip ≠ c.mate y := by cases b <;> simp [d,c,y,Config.make,config,Reverse.setup]
  have eq : project [d.bud,d.tip] = ∅ := project_make A s t x y (c.pair y)
  have left : project [y,c.mate y] = {i} := project_pair A s i b
  have right : project [c.mate y,y] = {i} := project_pair' A s i b
  have tiny : word [d.bud,d.tip] = [] := by simp [word,d,c,Config.make,config,Reverse.setup,letter]
  have forw : word [y,c.mate y] = [i.val] := by cases b <;> rfl
  have back : word [c.mate y,y] = [i.val] := by cases b <;> rfl
  change Writes (labels t) (value t) (reading t)
    ((growPlan A s t x y both).command (num z) (num (t.parent z))) z
    (value (c.discover t k x y both) z) (reading (c.discover t k x y both) z)
  cases both
  · have new : z = c.mate y := by
      simpa [Config.discover,Config.lower,Config.prepare,hz] using lab
    have out : value (c.discover t k x y false) z = value t x ∆ {i} := by
      simp only [value,Config.discover,Config.lower,Bool.false_eq_true,ite_false,ite_eq_left new,project_append,left]
    have spelled : reading (c.discover t k x y false) z = reading t x ++ [i.val] := by
      simp only [reading,Config.discover,Config.lower,Bool.false_eq_true,ite_false,ite_eq_left new,word_append,forw]
    rw [out,spelled]
    simp only [growPlan,Plan.command,Plan.grow,Plan.first,Plan.second,Plan.tip,
      Bool.false_eq_true,ite_false,ite_true,(positive z).ne',first,input_leaf]
    exact Writes.pair (mem_labels.mpr lx) _
  · have new : z = d.tip ∨ z = c.mate y ∨ z = y := by
      simpa [Config.discover,Config.instant,Config.lower,State.pivot,State.join,Config.prepare,
        hz,or_assoc,d,c,y] using lab
    by_cases tip : z = d.tip
    · have out : value (c.discover t k x y true) z = value t x := by
        subst z
        simp only [value,Config.discover,Config.instant,State.join,Config.lower,ite_true]
        change project (if d.tip = c.mate y then _ else if d.tip = y ∧ _ then _
          else (c.prepare t x y).liftPath d d.tip) = _
        simp [State.liftPath,Config.prepare,no,none,eq]
        rfl
      have spelled : reading (c.discover t k x y true) z = reading t x := by
        subst z
        simp only [reading,Config.discover,Config.instant,State.join,Config.lower,ite_true]
        change word (if d.tip = c.mate y then _ else if d.tip = y ∧ _ then _
          else (c.prepare t x y).liftPath d d.tip) = _
        simp [State.liftPath,Config.prepare,no,none,tiny]
        rfl
      rw [out,spelled]
      have name : num z = (growPlan A s t x y true).tip := congrArg num tip
      rw [Plan.command,ite_eq_left name]
      exact Writes.copy (mem_labels.mpr lx)
    · have out : value (c.discover t k x y true) z = value t x ∆ {i} := by
        rcases new.resolve_left tip with a|a
        · change project (if z = c.mate y then t.path x ++ [d.bud,d.tip] ++ [y,c.mate y]
            else _) = _
          rw [ite_eq_left a,project_append,project_append,eq,empty_right,left]
          rfl
        · change project (if z = c.mate y then _ else if z = y ∧ (some d.tip).isSome then
            t.path x ++ [d.bud,d.tip] ++ [c.mate y,y] else _) = _
          rw [ite_eq_right (a.symm ▸ pair.symm),ite_eq_left ⟨a,rfl⟩,
            project_append,project_append,eq,empty_right,right]
          rfl
      have spelled : reading (c.discover t k x y true) z = reading t x ++ [i.val] := by
        rcases new.resolve_left tip with a|a
        · change word (if z = c.mate y then t.path x ++ [d.bud,d.tip] ++ [y,c.mate y]
            else _) = _
          rw [ite_eq_left a,word_append,word_append,tiny,List.append_nil,forw]
          rfl
        · change word (if z = c.mate y then _ else if z = y ∧ (some d.tip).isSome then
            t.path x ++ [d.bud,d.tip] ++ [c.mate y,y] else _) = _
          rw [ite_eq_right (a.symm ▸ pair.symm),ite_eq_left ⟨a,rfl⟩,
            word_append,word_append,tiny,List.append_nil,back]
          rfl
      have diff : num z ≠ (growPlan A s t x y true).tip :=
        fun e => tip (Names.injective e)
      rw [out,spelled,Plan.command,ite_eq_right diff]
      change Writes _ _ _ (Cmd.pair (num z) (num x) ((num y+1)/2)) _ _ _
      rw [first,input_leaf]
      exact Writes.pair (mem_labels.mpr lx) _


end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}


def directed (d : Plan) (v u : ℕ) (high : Bool) : Cmd :=
  if high ∧ ¬d.grow ∧ v ≠ d.tip then Cmd.upper v d.second d.first u
  else d.command v u

theorem directed_dest (d : Plan) (v u : ℕ) (high : Bool) :
    (directed d v u high).dest = v := by
  unfold directed Plan.command
  split
  · rfl
  split
  · rfl
  split <;> rfl

structure Scheme (t w : State (Node n m) Bit) (d : Plan) (b : Node n m → Bool) : Prop where
  diagram : Diagram t w d
  keep : ∀ z, t.labeled z = true → reading w z = reading t z
  update : ∀ z, t.labeled z = false → w.labeled z = true →
    Writes (labels t) (value t) (reading t)
      (directed d (num z) (num (t.parent z)) (b z)) z (value w z) (reading w z)

theorem Scheme.discover (h : Physical.Discovery (config A s) t k x y)
    (loc : (config A s).Local t) (both : Bool) :
    Scheme t ((config A s).discover t k x y both) (growPlan A s t x y both) (fun _ => false) := by
  refine ⟨Diagram.discover h loc both,fun z hz => congrArg word (grows_unchanged h loc both hz),?_⟩
  intro z hz lab
  rw [directed,ite_eq_right (by simp)]
  exact Writes.discover h both hz lab

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}


def highFlag {X : Type} [DecidableEq X] (f : Fork X) (z : X) := decide (z ∈ f.high)

@[simp] theorem flag_iff {X : Type} [DecidableEq X] {f : Fork X} {z : X} :
    highFlag f z = true ↔ z ∈ f.high := decide_eq_true_iff

theorem Writes.join {tip anchor : ℕ} (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (arr : arrivals t f z) (ne : num z ≠ tip)
    (val : project (w.path z) =
      (project (t.path x) ∆ project (t.path y)) ∆ project (t.path (t.parent z)))
    (txt : word (w.path z) =
      graft (word (t.path (opposite f x y z))) (word (t.path (chosen f x y z)))
        (word (t.path (t.parent z)))) :
    Writes (labels t) (value t) (reading t)
      (directed (joinPlan x y tip anchor) (num z) (num (t.parent z)) (highFlag f z))
      z (value w z) (reading w z) := by
  obtain ⟨lx,ly⟩ := scan_ends scan
  have p := scan_parent scan found arr
  have hs : highFlag f z = true ↔ z ∈ f.high := flag_iff
  by_cases high : z ∈ f.high
  · have on : highFlag f z = true ∧ ¬(joinPlan x y tip anchor).grow ∧
        num z ≠ (joinPlan x y tip anchor).tip := ⟨hs.mpr high,by simp [joinPlan,Plan.grow],ne⟩
    rw [directed,ite_eq_left on,value,reading,val,txt,symmDiff_comm (project (t.path x))]
    simp only [opposite,chosen,ite_eq_left high]
    exact Writes.upper (L := value t) (U := reading t) ly lx p
  rw [directed,ite_eq_right (fun h => high (hs.mp h.1)),Plan.command,
    ite_eq_right (show num z ≠ (joinPlan x y tip anchor).tip from ne),value,reading,val,txt]
  simp only [opposite,chosen,ite_eq_right high]
  exact Writes.upper (L := value t) (U := reading t) lx ly p

theorem Scheme.reuse (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) :
    Scheme t ((config A s).reuse t k x y f) (joinPlan x y 0 0) (highFlag f) := by
  refine ⟨Diagram.reuse scan found,?_,?_⟩
  · intro z hz
    simp only [reading,Config.reuse,State.join,State.install,ite_eq_right (State.old_batch hz)]
  intro z fresh lab
  have mem : z ∈ t.batch (config A s) f := by
    simpa [Config.reuse,State.join,State.install,fresh] using lab
  have arr : arrivals t f z := State.batch_mem.mp mem
  exact Writes.join scan found arr (positive z).ne' (reuse_arrival scan found arr)
    (word_reuse scan found arr)

end GMP.Search.Routes

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z r : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m} {f : Fork (Node n m)}


theorem Scheme.insert {g : Node n m} (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (new : (config A s).NewArm t f g) :
    let d := (config A s).step t f g
    Scheme t ((config A s).insertArm t k x y f d) (joinPlan x y (num d.tip) (num d.c)) (highFlag f) := by
  intro d
  let w := t.pivot d
  have held (z) (h : w.labeled z = true) :
      ((config A s).insertArm t k x y f d).path z = w.path z :=
    (State.install_old (s := w) (c := config A s) (paths := w.armsPath f x y)
      (ret := some (d.g,d.bud)) (State.old_batch (f := f) h)).1
  refine ⟨Diagram.insert scan found new,?_,?_⟩
  · intro z hz
    rw [reading,held z (by simp [w,State.pivot,hz])]
    exact word_keep new.splice hz
  intro z fresh lab
  by_cases eq : z = d.tip
  · subst z
    have hit : w.labeled d.tip = true := by simp [w,State.pivot]
    rw [value,reading,held d.tip hit,project_tip new.splice,word_tip new.splice]
    simp only [directed,Plan.command,Plan.tip,joinPlan,ne_eq,not_true_eq_false,
      and_false,ite_false,ite_true]
    exact Writes.copy (mem_labels.mpr new.splice.anchor)
  have old : w.labeled z = false := by simp [w,State.pivot,fresh,eq]
  have mem : z ∈ w.batch (config A s) f := by
    unfold w at old ⊢
    simpa [Config.insertArm,State.join,State.install,old] using lab
  have arr : arrivals t f z := ⟨(State.batch_mem.mp mem).1,fresh⟩
  exact Writes.join scan found arr (fun e => eq (Names.injective e))
    (insertion_arrival scan found new arr) (word_insert scan found new arr)

end GMP.Search.Routes
