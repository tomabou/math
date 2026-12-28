import GMP.Near.Registry.Cover

/-!
# Persisting the extra ranks

Even unused candidate positions give the same answer after a
further pivot. Hence all previous breakpoints remain valid.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Near.Markers.Anchors
open GMP.Near.Markers
open GMP.Queries
open Scene.Day

open GMP.Near.Registry
open GMP.Near.Replay (slot_lt)
open GMP.Reduction.ArrayCode (load)

namespace EntryList

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {β : Fin 2} {R : ℕ → Node n m} {M : Near.Markers.Table}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

variable {xs ys : Candidates}
attribute [local irreducible] Near.Markers.get


variable {T' : h.Itinerary} {B' : h.Bag} {ℓ' : Tracks.Ledger G} {out' : Axis.Tape}

noncomputable def highest (B : h.Bag) : h.Group → ℕ
  | .inl J => if h : 0 < B.count (.inl J) then num (B.anchor J h) else 0
  | .inr _ => 0

noncomputable def ideal {A : h.Bag} (Y : (A.view ε).Day Z) (β : Fin 2) (z : Fin k) :=
  highest (A.next Y) (Y.sheet.slot (.inl (β,z))).group

theorem congruent {A A' : h.Bag} {Z' : Positions (Row n m)}
    (Y : (A.view ε).Day Z) (Y' : (A'.view ε).Day Z')
    (a : A = A') (b : Z = Z') (β : Fin 2) (z : Fin k) : ideal Y β z = ideal Y' β z := by
  subst A' Z'
  rfl

theorem ideal_eq (flight : T.Travels ε B ℓ) (log : T.Recorded ℓ.time out)
    (ok : PeakScan.Complete h out ℓ.time s₀) (hj : j < ℓ.time)
    (Y : ((T.spot j).view ε).Day (T.rows j)) (β : Fin 2) (z : Fin k) :
    visit h out ℓ.time s₀ j (z.val+1) β = ideal Y β z := by
  let A := T.spot j
  let u : Scene.Day.Cell k := .inl (β,z)
  unfold ideal
  cases e : (Y.sheet.slot (.inl (β,z))).group with
  | inl J =>
    have lo := A.slot_lower Y.relabel.1 u
    have hi := A.slot_upper Y.relabel.1 u
    change (Y.sheet.slot u).group = _ at e
    rw [e] at lo hi
    have use : 0 < ((T.spot j).next Y).count (.inl J) :=
      lt_of_le_of_lt (Nat.zero_le _) (lo.trans_le hi)
    rw [shell log hj Y e,highest,dite_eq_left use]
    have eq := (PeakScan.fields log hj Y u).1
    rw [e] at eq
    have cell : (Anchors.stamp (PeakScan.archive h out ℓ.time,
        Anchors.line k j (z.val+1) β.val)).1 = office (Tree.capacity n m) j (h.topID J) := eq
    simp only [Anchors.terminal,show (PeakScan.archive h out ℓ.time).1.2.1 = k from rfl,cell]
    exact PeakScan.tallest flight log ok hj Y u e use
  | inr p =>
    have eq := (PeakScan.fields log hj Y (.inl (β,z))).1
    rw [e] at eq
    have cell : (Anchors.stamp (PeakScan.archive h out ℓ.time,
        Anchors.line k j (z.val+1) β.val)).1 = office (Tree.capacity n m) j 0 := eq
    simp only [visit,Near.Registry.point,show (PeakScan.archive h out ℓ.time).1.2.1 = k from rfl,
      show (PeakScan.archive h out ℓ.time).1.1 = Tree.capacity n m from rfl,cell]
    simp [highest]

theorem agree (f : T.Travels ε B ℓ) (l : T.Recorded ℓ.time out)
    (g : T'.Travels ε B' ℓ') (l' : T'.Recorded ℓ'.time out')
    (a : Filled (source h M out ℓ.time) xs) (b : Filled (source h M out' ℓ'.time) ys)
    (hd : d ≤ k) (hj : j < ℓ.time) (hj' : j < ℓ'.time)
    (u : T.spot j = T'.spot j) (v : T.rows j = T'.rows j) (β : Fin 2) :
    load xs (row ℓ.time d (Near.Replay.slot j β)) =
      load ys (row ℓ'.time d (Near.Replay.slot j β)) := by
  obtain ⟨_,s,e⟩ := read a hd (slot_lt hj β)
  obtain ⟨_,s',e'⟩ := read b hd (slot_lt hj' β)
  rw [e,e',ask hj,ask hj']
  cases d with
  | zero => rw [zero,zero]
  | succ d =>
    obtain ⟨Y,_⟩ := f.step j hj
    obtain ⟨Y',_⟩ := g.step j hj'
    let z : Fin k := ⟨d,hd⟩
    rw [ideal_eq f l s hj Y β z,ideal_eq g l' s' hj' Y' β z,congruent Y Y' u v]

end EntryList
end GMP.Panels.FrozenChart

/-!
# Direct addressing of all listed point names

Stores one plus a replay slot, allowing a zero result on a miss.
Duplicates overwrite a valid old slot with a valid new one.
-/

namespace GMP.Near.Registry

open GMP.Queries.Digit GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Markers
open GMP.Near.Markers.Anchors GMP.Near.Fixed

variable {k cap w i j d q r : ℕ} {M : Markers.Table} {X : Tools}

namespace Index

abbrev File := Registry.Header × Candidates
variable {a : File} {s : Sparse}

def span (a : File) := 2*a.1.2.2
def room (a : File) := (a.1.2.1+1)*a.1.1
def limits (a : File) := (length a.1,room a)

def key (a : File) (i : ℕ) := office a.1.1 (i/span a) (load a.2 i)
def value (a : File) (i : ℕ) := i%span a+1
def cell (z : Write.Item File) := (key z.1.1 z.1.2,value z.1.1 z.1.2)

def limitsCode : Formula Bit limits := by fixed_formula
def cellCode : Formula Bit cell := by fixed_formula

def tabulate := Write.execute limitsCode cellCode
theorem checked : Checked Bit (fun a => keep a (tabulate a)) :=
  Write.checked limitsCode cellCode

structure Maps (a : File) (n : ℕ) (s : Sparse) : Prop where
  size : s.size = room a
  complete : ∀ i < n, Geo.read (s,key a i) ≠ 0
  sound : ∀ j, Geo.read (s,j) ≠ 0 → ∃ i < n, key a i = j ∧ Geo.read (s,j) = value a i

def Small (a : File) := ∀ i < length a.1, load a.2 i < a.1.1

theorem small (h : Small a) (hi : i < length a.1) : key a i < room a := by
  have e : i < (a.1.2.1+1)*span a := hi
  have gt : 0 < span a := Nat.pos_of_ne_zero (fun eq => by rw [eq,Nat.mul_zero] at e; omega)
  exact Anchors.inside ((Nat.div_lt_iff_lt_mul gt).mpr e) (h i hi)

theorem add (h : Small a) (hi : i < length a.1) (ok : Maps a i s) :
    Maps a (i+1) (Write.advance cell a i s) := by
  have lt : (cell ((a,i),s)).1 < s.size := (small h hi).trans_eq ok.size.symm
  have hit : Geo.read (Write.advance cell a i s,key a i) = value a i := Write.read_at lt
  have miss : ∀ j, key a i ≠ j → Geo.read (Write.advance cell a i s,j) = Geo.read (s,j) :=
    fun _ ne => Write.read_other (f := cell) (x := a) (i := i) ne
  refine ⟨by rw [Write.advance_size,ok.size],?_,?_⟩
  · intro j hj
    by_cases eq : key a i = key a j
    · rw [← eq,hit]
      exact Nat.succ_ne_zero _
    rw [miss _ eq]
    exact ok.complete j (by have : j ≠ i := fun e => eq (congrArg (key a) e.symm); omega)
  intro j gt
  by_cases eq : key a i = j
  · subst j
    exact ⟨i,Nat.lt_succ_self _,rfl,hit⟩
  rw [miss j eq] at gt ⊢
  obtain ⟨u,hp,q,e⟩ := ok.sound j gt
  exact ⟨u,hp.trans (Nat.lt_succ_self _),q,e⟩

theorem spec : ∃ C : ℕ, ∀ a, Small a → Maps a (length a.1) (tabulate a).1 ∧
    (tabulate a).2 ≤ C*(length a.1+1) := by
  obtain ⟨C,b⟩ := Write.spec limitsCode cellCode
  exact ⟨C,fun a h => b a (Maps a) ⟨rfl,by simp,by simp⟩ (fun _ i _ => add h i)⟩

end Index
end GMP.Near.Registry

namespace GMP.Near.Registry

open GMP.Queries.Digit GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Markers
open GMP.Near.Markers.Anchors GMP.Near.Fixed

variable {k cap w i j d q r : ℕ} {M : Markers.Table} {X : Tools}


namespace Index

variable {a : File} {s : Sparse}

def find (s : Sparse) (cap d q : ℕ) := Geo.read (s,office cap d q)

theorem found (ok : Maps a (length a.1) s) (hd : d ≤ a.1.2.1)
    (hr : r < span a) (e : load a.2 (office (span a) d r) = q) :
    find s a.1.1 d q ≠ 0 := by
  have pos : 0 < span a := (Nat.zero_le _).trans_lt hr
  have div : office (span a) d r / span a = d := by
    rw [office,Nat.mul_comm d,Nat.mul_add_div pos,Nat.div_eq_of_lt hr,Nat.add_zero]
  have hit := ok.complete (office (span a) d r) (Anchors.inside (Nat.lt_succ_of_le hd) hr)
  rw [key,div,e] at hit
  exact hit

theorem decode (ok : Maps a (length a.1) s) (h : Small a) (hq : q < a.1.1)
    (ne : find s a.1.1 d q ≠ 0) :
    ∃ r < span a, find s a.1.1 d q = r+1 ∧ load a.2 (office (span a) d r) = q := by
  obtain ⟨i,hi,eq,x⟩ := ok.sound _ ne
  obtain ⟨u,v⟩ := Anchors.unique (h i hi) hq eq
  have pos : 0 < span a := by
    change i < (a.1.2.1+1)*span a at hi
    exact Nat.pos_of_ne_zero (fun e => by rw [e,Nat.mul_zero] at hi; omega)
  refine ⟨_,Nat.mod_lt i pos,x,?_⟩
  rw [← u,office,Nat.mul_comm,Nat.div_add_mod]
  exact v

end Index
end GMP.Near.Registry

namespace GMP.Near.Registry

open GMP.Queries.Digit GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Markers
open GMP.Near.Markers.Anchors GMP.Near.Fixed

variable {k cap w i j d q r : ℕ} {M : Markers.Table} {X : Tools}

abbrev Data := Candidates × Sparse

def write (z : Registry.Input × Candidates) := Index.tabulate (z.1.2.1,z.2)
def build := Fixed.stage assign write

theorem checkedWrite : Checked Bit (fun z => keep z (write z)) := by
  have pre : Move Bit (fun z : Registry.Input × Candidates =>
      ((z.1.1,z.1.2.2),z.1.2.1,z.2)) := by certify_cost
  exact checkedFocus pre (w := fun z => ((z.1.1,z.2.1,z.1.2),z.2.2))
    (by certify_cost) (fun _ => rfl) Index.checked

theorem checked : Checked Bit (fun x => keep x (build x)) :=
  checkedStage checkedAssign checkedWrite

structure Ready (x : Registry.Input) (y : Data) : Prop where
  listed : Filled x y.1
  small : Index.Small (x.2.1,y.1)
  exactAt : Index.Maps (x.2.1,y.1) (length x.2.1) y.2

attribute [local irreducible] assign Index.tabulate

theorem build_spec : ∃ C : ℕ, ∀ x : Registry.Input, Markers.Accurate x.1.1 →
    (∀ y, Filled x y → Index.Small (x.2.1,y)) →
    Ready x (build x).1 ∧ (build x).2 ≤ C*(length x.2.1+1)*(depth x.1.1+1) := by
  obtain ⟨A,a⟩ := Registry.spec
  obtain ⟨B,b⟩ := Index.spec
  refine ⟨A+B+1,?_⟩
  intro x acc ok
  obtain ⟨f,cost⟩ := a x acc
  have small := ok _ f
  obtain ⟨e,fee⟩ := b (x.2.1,(assign x).1) small
  simp only [build,Fixed.stage,write,Cost.bind,Reduction.ArrayCode.keep]
  refine ⟨⟨f,small,e⟩,?_⟩
  generalize length x.2.1 = u at *
  generalize depth x.1.1 = v at *
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
  omega

end GMP.Near.Registry

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Near.Markers.Anchors
open GMP.Near.Markers
open GMP.Queries
open Scene.Day

open GMP.Near.Registry
open GMP.Near.Replay (slot_lt)
open GMP.Reduction.ArrayCode (load)

namespace EntryList

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {β : Fin 2} {R : ℕ → Node n m} {M : Near.Markers.Table}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

variable {xs ys : Candidates}
attribute [local irreducible] Near.Markers.get


theorem build : ∃ C : ℕ, ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {L : Library} {R : ℕ → Node n m} {M : Near.Markers.Table},
    Boundary.Prepared h R L M → ∀ out w, let x := source h M out w
      Ready x (Near.Registry.build x).1 ∧
      (Near.Registry.build x).2 ≤ C*((k+1)*(2*w)+1)*(Time.width (Tree.capacity n m)+1) := by
  obtain ⟨C,b⟩ := Near.Registry.build_spec
  refine ⟨C,?_⟩
  intro n m k G s t a h L R M p out w
  rw [← p.limit]
  exact b _ p.valid (fun _ e _ i => valid p e i)

end EntryList
end GMP.Panels.FrozenChart
