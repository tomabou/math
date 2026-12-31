import NR53.WallBirth

/-! The executable table is indexed by the cardinality of its original support. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a
variable {H C D : Static.Wall n r N} {i j l : ℕ}
    {p q : Node n r N × Node n r N} {stock : Depot F}
local notation "δ₀" => UMP.Frozen.Chart.positivePart (Config.frozen (Reverse.setup s Z N) t a)
local notation "δ₁" => keptPairs s Z t a
local notation "sub₀" => cuts s Z t a
local notation "tr₀" => ds.map Step2.pivot

section

abbrev Row (n r N : ℕ) (F : Type) := ℕ → Static.Entry n r N F
abbrev Drawer (F : Type) := Mem (Sheet F)

def readRow (b : Row n r N F) (R : UMP.Selection n) :=
  if R = ∅ then (0 : (Λ) → F) else (b R.card).read R

def rowAt (J : Static.Wall n r N) (b : Row n r N F) (k : ℕ) :=
  if k ≤ Static.capacity J then (b k).ids else []

def DisplaysRow (s : Selection n) (Z : Selection r) (t : UMP.HI.State (Node n r N) F)
    (a : ℕ) (J : Static.Wall n r N) (b : Row n r N F) (y : Drawer F) :=
  ∀ k, 0 < k → k ≤ 2*a+1 →
    OnList s Z t a (y k) (rowAt J b k) (readRow b)

def SolvedAt (s : Selection n) (Z : Selection r) (t : UMP.HI.State (Node n r N) F)
    (a : ℕ) (ps : List (UMP.Frozen.Pivot (Node n r N))) (J : Static.Wall n r N)
    (v : Drawer F) :=
  ∃ b : Row n r N F, Static.CorrectAt s Z t a ps J b ∧ DisplaysRow s Z t a J b v

omit [DecidableEq F] in
theorem solved_root (v : ∀ I : ↥(maxima s Z t a),
    SolvedAt s Z t a ps I.val (stock (handle s Z t a (.inl I))))
    (u : ∀ j k, 0 < k → k ≤ 2*a+1 → 0 < (stock j k).1 →
      ∃ q ∈ keptPairs s Z t a, HI.ident q.2 = j) :
    ∃ o : WallOutput s Z t a, o.Local ps ∧ RecordsAt o stock := by
  choose b c z using v
  refine ⟨b,?_,⟨fun I => z I,u⟩⟩
  intro I k l g
  exact c I k l ((le_min_iff.mp g).1)

end

/-! Every wall is addressed by the split bud reported in its birth round. -/
namespace Ordered
variable (h : Ordered s Z t a ds w)

section

def key (J : ↥(sub₀)) := socket w (h.index J)

include h in
theorem external : ExternalBuds (δ₀) (δ₁) := by
  obtain ⟨_,h₀,_,_,_,_,g,hit⟩ := h.ready.grading.trace
  exact (scheduleLog_contacts h₀ g h.ready.grading.cap hit).reduced_external_buds

theorem split (J : ↥(sub₀)) :
    ∃ p, ExternalBuds.Split (δ₁) J.val p ∧ h.key J = HI.ident p.2 := by
  obtain ⟨_,p,m,g,b,e⟩ := h.ready.grading.chart.birth _ J.property
  have u : p ∈ (δ₁) :=
    retained_iff_positive.mpr ⟨m,_,J.property,fun eq => b (eq.mp g)⟩
  refine ⟨p,⟨u,g,b⟩,?_⟩
  have a := ((h.where_at J).2 p.1).mpr g
  have d := (e p.1).mp g
  rw [(h.where_at J).1] at d
  rw [HI.Capture.cell,test,decide_eq_true_eq] at a
  exact Nat.succ.inj (a.symm.trans d)

theorem split_key {J : ↥(sub₀)} (m : ExternalBuds.Split (δ₁) J.val p) :
    h.key J = HI.ident p.2 := by
  obtain ⟨q,u,e⟩ := h.split J
  rwa [h.external.split_unique J.property m u]

theorem key_root (I : ↥(maxima s Z t a)) :
    h.key ⟨I.val,(mem_filter.mp I.property).1⟩ = handle s Z t a (.inl I) := by
  obtain ⟨_,h₀,_,_,_,_,g,hit⟩ := h.ready.grading.trace
  have c := scheduleLog_contacts h₀ g h.ready.grading.cap hit
  rw [handle,lookupBud_eq c]
  obtain ⟨q,m,l,b,e⟩ := bud_spec c I
  rw [e]
  exact h.split_key (J := ⟨I.val,(mem_filter.mp I.property).1⟩) (p := q) ⟨m,l,b⟩

theorem nested {J K : ↥(sub₀)} (eq : h.key J = h.key K) (lt : h.index J < h.index K) :
    J.val ⊂ K.val := by
  obtain ⟨p,u,e⟩ := h.split J
  obtain ⟨q,v,g⟩ := h.split K
  have z : p = q := h.external.unique _ u.1 _ v.1
    (HI.ident_inj (e.symm.trans (eq.trans g)))
  subst q
  have ne : J.val ≠ K.val := fun x => lt.ne (congrArg h.index (Subtype.ext x))
  rcases h.external.tree _ J.property _ K.property _ u.2.1 v.2.1 with s|s
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨s,ne⟩
  · exact (lt.asymm (h.strict (Finset.ssubset_iff_subset_ne.mpr ⟨s,ne.symm⟩))).elim

end

/-! A child drawer is still current at its parent's visit, even when their socket is inherited. -/
def Present (i : ℕ) (J : ↥(sub₀)) :=
  h.index J < i ∧ ∀ K : ↥(sub₀), h.key K = h.key J → h.index K < i → h.index K ≤ h.index J

theorem child (J K : ↥(sub₀)) (c : ExternalBuds.Child (δ₀) J.val K.val) :
    h.Present (h.index J) K := by
  refine ⟨h.strict c.2.1,fun L e g => ?_⟩
  by_contra! p
  have u := c.2.2 _ L.property (h.nested e.symm p)
  rcases eq_or_ssubset_of_subset u with eq|sub
  · exact g.ne (congrArg h.index (Subtype.ext eq.symm))
  · exact g.asymm (h.strict sub)

theorem root (I : ↥(maxima s Z t a)) :
    h.Present (countAt w) ⟨I.val,(mem_filter.mp I.property).1⟩ := by
  refine ⟨h.bound _,fun K e _ => ?_⟩
  by_contra! u
  have b := h.nested e.symm u
  exact b.2 (mem_filter.mp I.property |>.2 K.val K.property b.1 |>.ge)

theorem previous {J K : ↥(sub₀)} (u : h.Present (h.index J + 1) K)
    (e : K ≠ J) : h.Present (h.index J) K ∧ h.key K ≠ h.key J := by
  have ne : h.index K ≠ h.index J :=
    fun z => e (h.names.symm.injective (Fin.ext z))
  have p := lt_of_le_of_ne (Nat.le_of_lt_succ u.1) ne
  exact ⟨⟨p,fun L y l => u.2 L y (Nat.lt_succ_of_lt l)⟩,
    fun b => p.not_ge (u.2 J b.symm (Nat.lt_succ_self _))⟩

end Ordered

/-! A row stores both bit masks and short lists for the supports of its records. -/
section

abbrev Supports := Mem (Mem Ids)
abbrev Block (F : Type) := Drawer F × Supports
abbrev Library (F : Type) := Depot F × Mem Supports

def emptyLib (F : Type) [Field F] : Library F :=
  (fun _ _ => idle F,fun _ _ _ => (0,fun _ => 0))

def fetch (l : Library F) (i : ℕ) : Block F := (l.1 i,l.2 i)
def save (l : Library F) (i : ℕ) (z : Block F) : Library F :=
  (store l.1 i z.1,store l.2 i z.2)

def Indexed (n a : ℕ) (z : Block F) :=
  ∀ k, 0 < k → k ≤ 2*a+1 → ∀ i < (z.1 k).1, Lists ((z.1 k).2 i).1 n (z.2 k i)

def StoresBlock (s : Selection n) (Z : Selection r) (t : UMP.HI.State (Node n r N) F)
    (a : ℕ) (ps : List (UMP.Frozen.Pivot (Node n r N))) (J : Static.Wall n r N)
    (z : Block F) := SolvedAt s Z t a ps J z.1 ∧ Indexed n a z

variable {s₀ : Library F} {z₁ : Block F}

namespace Ordered
variable (h : Ordered s Z t a ds w)

def Children (J : ↥(sub₀)) (l : Library F) :=
  ∀ K : ↥(sub₀), ExternalBuds.Child (δ₀) J.val K.val →
    StoresBlock s Z t a (tr₀) K.val (fetch l (h.key K))

structure Coherent (i : ℕ) (l : Library F) : Prop where
  present : ∀ K : ↥(sub₀), h.Present i K → StoresBlock s Z t a (tr₀) K.val (fetch l (h.key K))
  origin : ∀ j k, 0 < k → k ≤ 2*a+1 → 0 < (l.1 j k).1 →
    ∃ q ∈ (δ₁), HI.ident q.2 = j

theorem start : h.Coherent 0 (emptyLib F) :=
  ⟨fun _ p => (Nat.not_lt_zero _ p.1).elim,fun _ _ _ _ p => (Nat.not_lt_zero _ p).elim⟩

theorem children (J : ↥(sub₀)) (p : h.Coherent (h.index J) s₀) : h.Children J s₀ :=
  fun K c => p.present K (h.child J K c)

theorem update (J : ↥(sub₀)) (l : h.Coherent (h.index J) s₀)
    (z : StoresBlock s Z t a (tr₀) J.val z₁) :
    h.Coherent (h.index J + 1) (save s₀ (h.key J) z₁) := by
  constructor
  · intro K p
    by_cases eq : K = J
    · subst K
      simpa only [save,fetch,store_same] using z
    obtain ⟨k,e⟩ := h.previous p eq
    rw [fetch,save]
    simp only [store_other _ _ e]
    exact l.present K k
  · intro j k lo hi nz
    by_cases eq : j = h.key J
    · obtain ⟨p,u,e⟩ := h.split J
      exact ⟨p,u.1,e.symm.trans eq.symm⟩
    apply l.origin j k lo hi
    simpa only [save,store_other _ _ eq] using nz

theorem done (l : h.Coherent (countAt w) s₀) :
    ∃ o : WallOutput s Z t a, o.Local (tr₀) ∧ RecordsAt o s₀.1 := by
  apply solved_root _ l.origin
  intro I
  rw [← h.key_root I]
  exact (l.present _ (h.root I)).1

end Ordered

end

/-! Composition of a per-wall operation in registration order. The library update and readout are explicit. -/
section
open Route
variable {B : Type} {δ : ℝ} {c : HI.Simulation F}

section

abbrev Query (F B : Type) := ((Atlas F × B) × ℕ) × Library F

structure Processor (F B : Type) [Field F] [DecidableEq F] where
  plan : Atlas F → B
  compute : Query F B → Block F
  spec : ∀ {n r N a} {s : Selection n} {Z : Selection r}
    {t : UMP.HI.State (Node n r N) F} {ds : List (Step2 (Node n r N))} {w : Atlas F}
    (h : Ordered s Z t a ds w) (J : ↥(cuts s Z t a)) (l : Library F), h.Children J l →
      StoresBlock s Z t a (ds.map Step2.pivot) J.val (compute (((w,plan w),h.index J),l))

namespace Processor
variable (p : Processor F B)

def memory (w : Atlas F) :=
  scan (emptyLib F) (fun i l => save l (socket w i) (p.compute (((w,p.plan w),i),l)))

def used (w : Atlas F) (i : ℕ) : Query F B := (((w,p.plan w),i),p.memory w i)

theorem written (h : Ordered s Z t a ds w) (b : i ≤ countAt w) :
    h.Coherent i (p.memory w i) := by
  induction i with
  | zero => exact h.start
  | succ i ih =>
    let J := h.names ⟨i,b⟩
    have e : h.index J = i := h.at_eq _
    have l : h.Coherent (h.index J) (p.memory w (h.index J)) := by
      rw [e];exact ih (Nat.le_of_succ_le b)
    have u := h.update J l (p.spec h J _ (h.children J l))
    rw [Ordered.key,e] at u
    exact u

def cache (c : HI.Simulation F) : Cache F where
  sim := c
  read w := (p.memory w (countAt w)).1
  spec z d h := by
    obtain ⟨v,ds,x,y,u⟩ := hit h
    obtain ⟨g⟩ := chronological c h u
    exact ⟨v,ds,x,y,u,g.done (p.written g le_rfl)⟩

end Processor

end

/-! The loop is paid according to the sum of its actual per-wall budgets. -/
section

theorem fixed_emptyLib : Fixed F (fun _ : X => emptyLib F) :=
  fixed_idle.empty.empty.pair ((Fixed.num 0).pair (Fixed.num 0).empty).empty.empty.empty

theorem fixed_socket {f : X → Atlas F} {j : X → ℕ} (u : Fixed F f) (b : Fixed F j) :
    Fixed F (fun x => socket (f x) (j x)) :=
  (u.fst.snd.snd.snd.snd.get b).rem u.fst.fst.snd

theorem fixed_save {f : X → Library F} {g : X → Block F} {j : X → ℕ}
    (u : Fixed F f) (b : Fixed F j) (v : Fixed F g) :
    Fixed F (fun x => save (f x) (j x) (g x)) :=
  (u.fst.put b v.fst).pair (u.snd.put b v.snd)

namespace Processor

def snapshot (c : HI.Simulation F) (i : Tower F) := atlas c i.val.1 i.val.2
def length (c : HI.Simulation F) (i : Tower F) := countAt (snapshot c i)
variable {p : Processor F B}

structure Bounded (p : Processor F B) (c : HI.Simulation F) (δ : ℝ)
    (u : Tower F → ℕ → ℝ) (k : ℕ) : Prop where
  plan : Paid F (snapshot c) (fun i => p.plan (snapshot c i)) (Bands.charge δ)
  low : ∀ i j, j < length c i → 1 ≤ u i j
  total : ∀ i, ∑ j ∈ range (length c i), u i j ≤ k * Bands.charge δ i
  work : Paid F (fun j : Tick (length c) => p.used (snapshot c j.1) j.2.val)
    (fun j => p.compute (p.used (snapshot c j.1) j.2.val)) (fun j => u j.1 j.2.val)

variable {u₀ : Tower F → ℕ → ℝ}

theorem Bounded.fast (b : p.Bounded c δ u₀ k) (hδ : 0 < δ) :
    (p.cache c).Fast δ := by
  let a := fun i => (snapshot c i,p.plan (snapshot c i))
  let T := Bands.charge δ (F := F)
  have b₀ : Budget T := fun i => (Bands.budget hδ i).1
  let v := Fixed.var (F := F) (X := Atlas F × B)
  have h : Paid F a (fun i => p.memory (snapshot c i) (length c i)) T := by
    apply Paid.amortized (n := length c) (s := fun i => p.memory (snapshot c i))
      (U := u₀) b₀ b.low k b.total
      (v.fst.fst.snd.snd.snd.fst.paid a b₀) (fixed_emptyLib.paid a b₀)
    let x := Fixed.var (F := F) (X := Query F B × Block F)
    exact (Paid.input.pair b.work).thenFixed
      (fixed_save x.fst.snd (fixed_socket x.fst.fst.fst.fst x.fst.fst.snd) x.snd)
      (fun j => b.low _ _ j.2.isLt)
  exact (Paid.input.pair b.plan).seq h.fst

theorem Bounded.menu (b : p.Bounded c δ u₀ k) (hδ : 0 < δ) :
    MenuCost (2+δ) (oneRate (2+δ)) (HI.first F)
      (p.cache c).collect.generator.builder.higher.install :=
  (b.fast hδ).menu hδ

end Processor

end

end

/-! A constant number of cell reads locates the cut born at a prescribed round and containing a prescribed vertex. -/
section

def addresses (w : Atlas F) := inverse w.1.2.2.2
def lookupIndex (w : Atlas F) (m : Mem ℕ) (k x : ℕ) :=
  let j := m (k*w.1.1.2 + (belongs w.1 k x-1))
  if j < countAt w ∧ clock w.1 j = k ∧ HI.Capture.cell w.1 j x = true
    then j else countAt w

def occurrence (w : Atlas F) (k x : ℕ) := lookupIndex w (addresses w) k x

namespace Ordered
variable (h : Ordered s Z t a ds w)

theorem index_inj : Function.Injective h.index :=
  fun _ _ e => h.names.symm.injective (Fin.ext e)

theorem address (J : ↥(sub₀)) :
    addresses w (w.1.2.2.2.2 (h.index J)) = h.index J := by
  obtain ⟨m,e⟩ := Refine.last_mem w.1.2.2.2.2 (h.bound J)
  let i : Fin (countAt w) := ⟨_,m⟩
  have l : h.names i = J := by
    apply Subtype.ext
    ext x
    rw [← (h.lookup i).2,← (h.where_at J).2]
    unfold HI.Capture.cell
    change test _ _ (w.1.2.2.2.2 (Refine.last _ _ _)) _ = _ ↔ _
    rw [e]
  exact (h.at_eq i).symm.trans (congrArg h.index l)

theorem occurrence_eq (J : ↥(sub₀)) (k : ℕ) (x : Node n r N) :
    occurrence w k (HI.ident x) = h.index J ↔ t.tick J.val = k ∧ x ∈ J.val := by
  have b := h.bound J
  have u := (h.where_at J).2 x
  rw [occurrence,lookupIndex,(h.where_at J).1,← u]
  constructor
  · split
    · rename_i g
      intro e
      rw [← e]
      exact g.2
    · omega
  · rintro ⟨rfl,m⟩
    have e := m
    rw [HI.Capture.cell,test,decide_eq_true_eq] at e
    change belongs w.1 (clock w.1 (h.index J)) (HI.ident x) = socket w (h.index J)+1 at e
    have q : clock w.1 (h.index J)*w.1.1.2 + socket w (h.index J) =
        w.1.2.2.2.2 (h.index J) := by
      rw [clock,socket,mul_comm,Nat.div_add_mod]
    rw [e,Nat.add_sub_cancel,q,h.address J,ite_eq_left ⟨b,rfl,m⟩]

end Ordered

end

end NR53.Ladder.Wall
