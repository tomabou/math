import GMP.Panels.Word.CompileAll
import GMP.Structures.Generate
import GMP.Shell.Position
import GMP.Time.Search.Frozen
import GMP.Panels.Word.Readout
import GMP.Panels.Decoder.Entrance

/-!
# Word lookup for active shell labels

Initialize a row of persistent roots by one evaluation of the frozen gate
tape and one pass over the position array.  Recover a shell's active
labels in their order on the path from the frozen tip to the exit, by
skipping the tip prefix.  Both the prefix length and the exit root are
available by a direct position query.
-/

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}

open GMP.Search.Routes GMP.Shell


open GMP.Structures.Generation

abbrev Grid := Array GMP.Shell.Position
abbrev Source := Grid × ℕ × Table
abbrev Archive := Grid × Book

def target (z : Source) (i : ℕ) :=
  refAt z.2.1 z.2.2 (GMP.Shell.Position.readAt z.1 i).path

def resolve (e : Source × ℕ) : Run (Source × Ref) :=
  Cost.bind (Cost.read e.1.1 e.2 GMP.Shell.Position.blank) fun p =>
  Cost.bind (get (e.1.2,p.path)) fun r => ret (e.1,r)

theorem resolve_checked : Checked Bit resolve := by certify_cost [get_checked]

theorem resolve_spec (z : Source) (n : ℕ) : Calls resolve z n (target z) 12 := by
  intro i _
  obtain ⟨eq,fee⟩ := get_spec z.2.1 z.2.2 (GMP.Shell.Position.readAt z.1 i).path
  unfold GMP.Shell.Position.readAt at *
  simp only [resolve,Cost.bind,Cost.read,ret,eq]
  simp only [Prod.mk.eta] at fee
  exact ⟨rfl,by omega⟩

def emit := GMP.Structures.Generation.fill resolve nil

theorem emit_checked : Checked Bit emit :=
  GMP.Structures.Generation.fill_checked (by certify_cost) resolve_checked nil

def material (w : Grid × Session) : Run (Archive × File) :=
  Cost.bind (Cost.size w.1) fun n =>
  let r := Cost.frame emit ((w.2.1,w.2.2.1),n,w.1,w.2.1.labels,w.2.2.2)
  (((r.1.2.1.1,r.1.1.1),r.1.1.2,r.1.2.2),r.2)

theorem material_checked : Checked Bit material := by
  have size : Expr Bit (fun z : Grid × Session => Cost.size z.1) := by certify_cost
  have mv : Move Bit (fun z : (Grid × Session) × ℕ =>
      ((z.1.2.1,z.1.2.2.1),z.2,z.1.1,z.1.2.1.labels,z.1.2.2.2)) := by certify_cost
  have out : Move Bit (fun r : (Book × Store) × Source × Table =>
      ((r.2.1.1,r.1.1),r.1.2,r.2.2)) := by certify_cost
  have result := Checked.input mv (Checked.frame emit_checked)
  exact Checked.bind size (.output result out)

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}

open GMP.Search.Routes GMP.Shell


variable {m N : ℕ} {t : Table} {W : Words} {d : Book} {V : ℕ → UMP.Selection m}

def stored (f : File) (i : ℕ) := f.2[i]?.getD nil

def Ready (z : Archive) (f : File) (W : Words) :=
  ∀ i < z.1.size, (GMP.Shell.Position.readAt z.1 i).path < z.2.next →
    Root f.1 (stored f i) (W (GMP.Shell.Position.readAt z.1 i).path)

theorem material_spec (ok : d.Good V) (rows : Grid) (complete : Complete A t m d.used W) :
    let out := material (rows,d,A,t)
    out.1.1 = (rows,d) ∧ Ready (rows,d) out.1.2 W ∧ out.2 ≤ 5+19*rows.size := by
  obtain ⟨same,records,cost⟩ := (resolve_spec (rows,d.labels,t) rows.size).spec nil
  simp only [material,Cost.bind,Cost.size,Cost.frame,emit,same]
  rw [Nat.mul_comm rows.size] at cost
  refine ⟨trivial,?_,by omega⟩
  intro i hi within
  simp only [stored,records.2 _ hi,Option.getD_some,target]
  rw [Book.next] at within
  rw [ok.labels] at within ⊢
  exact complete.2 _ within

def cache (z : Archive) : Run (Archive × File) :=
  Cost.bind (Cost.frame compile z) material

theorem cache_checked : Checked Bit cache := .pipe (.frame compile_checked) material_checked

theorem cache_spec (ok : d.Good V) (rows : Grid) (txt : Text m N d W) :
    let out := cache (rows,d)
    out.1.1 = (rows,d) ∧ Ready (rows,d) out.1.2 W ∧
      out.2 ≤ 11 + 19*rows.size + (90 + 243*Nat.log 2 N)*d.used := by
  obtain ⟨same,complete,cost⟩ := compile_spec ok txt
  obtain ⟨keep,ready,fee⟩ := material_spec ok rows complete
  have state : (compile d).1 = (d,(compile d).1.2) := Prod.ext same rfl
  simp only [cache,Cost.bind,Cost.frame]
  rw [state]
  simp only [Prod.mk.eta] at fee
  exact ⟨keep,ready,by omega⟩

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}

open GMP.Search.Routes GMP.Shell


open GMP.Search

abbrev Retained := (Probe.Codes × Frozen.Size × Frozen.Rows × Climb.Guide × Array ℕ) ×
  (Frozen.Stage × Ancestry.Table) × Timeline.Table × Array ℕ

def separate (a : Frozen.Archive) : Retained × Archive :=
  let p := a.palette
  let s := p.1
  (((a.codes,s.1,s.2.1,s.2.2.1,a.paths.2),p.2,a.2),a.positions,a.paths.1)

def rebuild (z : Retained × Archive × File) : Frozen.Archive × File :=
  let p := z.1.1
  let rows := p.2.2
  let phys : Frozen.Physical := (p.2.1,rows.1,rows.2.1,z.2.1.2,rows.2.2)
  (((p.1,(phys,z.1.2.1),z.2.1.1),z.1.2.2),z.2.2)

def extract (a : Frozen.Archive) : Run (Frozen.Archive × File) :=
  let r := Cost.frame cache (separate a)
  (rebuild r.1,r.2)

theorem separate_move : Move Bit separate := by unfold separate; certify_cost

theorem rebuild_move : Move Bit rebuild := by unfold rebuild; certify_cost

theorem extract_checked : Checked Bit extract :=
  Checked.output (.input separate_move (.frame cache_checked)) rebuild_move

theorem extract_spec {N m : ℕ} {W : Words} {V : ℕ → UMP.Selection m} {a : Frozen.Archive}
    (ok : a.paths.1.Good V) (txt : Text m N a.paths.1 W) :
    (extract a).1.1 = a ∧ Ready (a.positions,a.paths.1) (extract a).1.2 W ∧
      (extract a).2 ≤ 11+19*a.positions.size+(90+243*Nat.log 2 N)*a.paths.1.used := by
  obtain ⟨same,valid,fee⟩ := cache_spec ok a.positions txt
  have e : (separate a).2 = (a.positions,a.paths.1) := rfl
  simp only [extract,Cost.frame,e]
  refine ⟨?_,valid,fee⟩
  unfold rebuild
  rw [same]
  rfl

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


abbrev Ask := File × ℕ × ℕ × ℕ

def pull (z : Table × Slice × Store) : Run (File × Array ℕ) :=
  let out := Cost.frame collect z
  (((out.1.2.1,out.1.1),out.1.2.2),out.2)

theorem pull_checked : Checked Bit pull := by
  have mv : Move Bit (fun z : Table × Store × Array ℕ => ((z.2.1,z.1),z.2.2)) := by
    certify_cost
  exact Checked.output (Checked.frame collect_checked) mv

def ask (z : Ask) : Run (File × Array ℕ) :=
  Cost.bind (Cost.read z.1.2 z.2.1 nil) fun r =>
  Cost.bind (Cost.read z.1.2 z.2.2.1 nil) fun b =>
  Cost.bind (Cost.sub z.2.2.2 (len b)) fun n =>
  pull (z.1.2,(len b,n,r),z.1.1)

theorem ask_checked : Checked Bit ask := by certify_cost [pull_checked]

theorem ask_spec {f : File} (l : Root f.1 (stored f i) x)
    (r : Root f.1 (stored f j) y) :
    let out := ask (f,i,j,x.length)
    out.1 = (f,(x.drop y.length).toArray) ∧
      out.2 ≤ 9+(10+24*ht (stored f i))*(x.length-y.length) := by
  obtain ⟨keep,fee⟩ := collect_spec l y.length
  simp only [ask,pull,Cost.bind,Cost.read,Cost.sub,Cost.frame]
  unfold stored at *
  rw [r.size,keep]
  exact ⟨rfl,by omega⟩

end GMP.Panels.Rope

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names GMP.Search.Routes
open UMP.HI Finset

variable {n m k i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    (h : FrozenChart G s t k a) {x y : Node n m}
    {J : h.Peak} {W : Words} {z : Rope.File}


theorem letter_iff {r : ℕ} :
    letter x = some r ↔ ∃ p : Fin m, x = .inl (p,false) ∧ p.val = r := by
  rcases x with ⟨i,b⟩|x
  · cases b <;> simp [letter]
  simp [letter]

theorem word_nodup {v : List (Node n m)} (nd : v.Nodup) : (Routes.word v).Nodup := by
  refine List.Nodup.filterMap ?_ nd
  intro x y i l r
  obtain ⟨p,rfl,hp⟩ := letter_iff.mp l
  obtain ⟨q,rfl,hq⟩ := letter_iff.mp r
  rw [Fin.ext (hp.trans hq.symm)]

theorem word_iff {v : List (Node n m)} :
    i ∈ Routes.word v ↔ ∃ p : Fin m, (.inl (p,false)) ∈ v ∧ p.val = i := by
  rw [Routes.word,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨p,rfl,hp⟩ := letter_iff.mp e
    exact ⟨p,hx,hp⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨_,hp,rfl⟩

theorem word_mem (lab : t.labeled x = true) :
    i ∈ Routes.word (t.path x) ↔ ∃ p ∈ h.path x, p.val = i := by
  simp only [word_iff,h.path_mem lab false]

theorem word_length (lab : t.labeled x = true) :
    (Routes.word (t.path x)).length = h.level x := by
  have names := word_nodup (h.ok.2.2.1.simple _ lab)
  have e : (Routes.word (t.path x)).toFinset = (h.path x).image Fin.val := by
    ext i
    rw [List.mem_toFinset,mem_image,h.word_mem lab]
  rw [← List.toFinset_card_of_nodup names,e,card_image_of_injective _ Fin.val_injective,
    h.path_size lab]

end GMP.Panels.FrozenChart

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names GMP.Search.Routes
open UMP.HI Finset

variable {n m k i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    (h : FrozenChart G s t k a) {x y : Node n m}
    {J : h.Peak} {W : Words} {z : Rope.File}


theorem drop_mem {l r : List ℕ} (simple : (l++r).Nodup) :
    i ∈ r ↔ i ∈ l++r ∧ i ∉ l := by
  constructor
  · intro hr
    exact ⟨List.mem_append_right _ hr,fun hl =>
      (List.nodup_append.mp simple).2.2 _ hl _ hr rfl⟩
  exact fun ⟨e,h⟩ => (List.mem_append.mp e).resolve_left h

theorem record_drop (hi : h.Outer i) (mem : x ∈ h.members i) :
    Decoder.Recorded (h.active i x) ((Routes.word (t.path x)).drop (h.base i)).toArray := by
  have lab := h.frame.date.covered _ (h.frame.date.member hi.1.1) _ mem
  have parent := h.parent_label hi
  obtain ⟨q,eq,_⟩ := h.entrance hi mem
  have sz : (Routes.word (h.stem i)).length = h.base i := by
    rw [stem,h.word_length parent,← h.path_size parent]
    exact h.front_size hi
  have formula := congrArg Routes.word eq
  rw [word_append] at formula
  have nd := word_nodup (h.ok.2.2.1.simple _ lab)
  rw [formula] at nd
  unfold Decoder.Recorded
  rw [List.toList_toArray,formula,← sz,List.drop_left]
  refine ⟨(List.nodup_append.mp nd).2.1,?_⟩
  intro j
  rw [drop_mem nd,← formula,h.word_mem lab,stem,h.word_mem parent,h.active_eq hi mem]
  simp only [mem_sdiff,front]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,outside⟩
    exact ⟨p,⟨hp,fun h => outside ⟨_,h,rfl⟩⟩,rfl⟩
  rintro ⟨p,⟨hp,hq⟩,rfl⟩
  refine ⟨⟨_,hp,rfl⟩,?_⟩
  rintro ⟨u,hu,e⟩
  exact hq (Fin.ext e ▸ hu)

end GMP.Panels.FrozenChart

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names GMP.Search.Routes
open UMP.HI Finset

variable {n m k i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    (h : FrozenChart G s t k a) {x y : Node n m}
    {J : h.Peak} {W : Words} {z : Rope.File}


include h in
theorem found_word (index : Indexed a.paths (labels t) W (reading t))
    (cache : Rope.Ready (a.positions,a.paths.1) z W)
    (key : Frozen.through a.cuts (num x) = num y) (lab : t.labeled y = true) :
    Rope.Root z.1 (Rope.stored z (num x)) (Routes.word (t.path y)) := by
  have e : (GMP.Shell.Position.readAt a.positions (num x)).path =
      Paths.ref a.paths.2 (num y) := (h.positions.path _).trans (congrArg _ key)
  have lt := Paths.Data.ready h.image y (mem_labels.mpr lab)
  have k : num x < a.positions.size := by rw [h.positions.size]; exact Names.bound _
  have root := cache _ k (e.symm ▸ lt)
  dsimp only at root
  rw [e,index.atLabel _ (mem_labels.mpr lab)] at root
  exact root

theorem word_query (index : Indexed a.paths (labels t) W (reading t))
    (cache : Rope.Ready (a.positions,a.paths.1) z W) (sc : h.scanned J j x) :
    let out := Rope.ask (z,num x,h.topID J,h.level x)
    ∃ X, out.1 = (z,X) ∧ Decoder.Recorded (h.active J.val x) X ∧
      out.2 ≤ 9+(10+24*Nat.log 2 (GMP.Tree.capacity n m))*j := by
  have hi := h.peak J
  have lab := h.frame.date.covered _ (h.frame.date.member hi.1.1) _ sc.1
  have tip := h.frame.date.labeled hi.1.1
  have read : Frozen.through a.cuts (num x) = num x := by
    rw [Frozen.through,ite_eq_left (h.recorded.exit h.frame hi.1 sc.1)]
  have left := h.found_word index cache read lab
  have right := h.found_word index cache (h.recorded.entrance hi.1 hi.2) tip
  have lim : (Routes.word (t.path x)).length ≤ GMP.Tree.capacity n m := by
    have size := (h.ok.2.2.1.simple _ lab).length_le_card
    rw [GMP.Search.Names.width] at size
    exact (word_short _).trans (by unfold GMP.Tree.capacity; omega)
  have dep := left.depth lim
  obtain ⟨result,cost⟩ := Rope.ask_spec left right
  rw [h.word_length lab,h.word_length tip] at result cost
  change (Rope.ask (z,num x,h.topID J,h.level x)).2 ≤
    9+(10+24*Rope.ht (Rope.stored z (num x)))*(h.level x-h.base J.val) at cost
  rw [sc.2.2,Nat.add_sub_cancel_left] at cost
  refine ⟨_,result,h.record_drop hi sc.1,?_⟩
  rw [sc.2.2]
  exact cost.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ dep) _)) _)

end GMP.Panels.FrozenChart
