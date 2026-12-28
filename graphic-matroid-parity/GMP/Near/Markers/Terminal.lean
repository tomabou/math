import GMP.Near.Markers.Winners
import GMP.Correction.Axis
import GMP.Panels.Schedule.FiledName

/-!
# All chronological terminal anchors in one pass

Use two selected upper addresses at every noncentral level,
and the right address alone at the central level. One entry
per day and shell retains the index of its tallest selected slot.
-/

namespace GMP.Near.Markers.Anchors

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Shell

variable {cap k t j i : ℕ} {out : Axis.Tape} {a : Array Meta} {s : Sparse}


abbrev Archive := (ℕ × ℕ × ℕ) × Axis.Tape × Array Meta

def spines (k : ℕ) := 2*k+1
def index (k j l : ℕ) := j*spines k+l

def dims (x : Archive) := (x.1.2.2*spines x.1.2.1,x.1.2.2*x.1.1)

def address (z : Archive × ℕ) :=
  let k := z.1.1.2.1
  let j := z.2/spines k
  let l := z.2%spines k
  let v := k+1
  let d := l/2
  let p := (Axis.lookup (z.1.2.1,v,j,d)).1
  if decide (l=2*k) || decide (l%2=1) then p.2.1 else p.1.1

def district (m : Meta) := if m.kind < 3 then 0 else m.shell
def office (cap j H : ℕ) := j*cap+H

def stamp (z : Archive × ℕ) :=
  let r := address z
  let m := Meta.readAt z.1.2.2 r
  let j := z.2/spines z.1.1.2.1
  (office z.1.1.1 j (district m),m.step)

def dimsCode : Formula Bit dims := by fixed_formula
def addressCode : Formula Bit address := by fixed_formula [Axis.code]
def stampCode : Formula Bit stamp := by fixed_formula [addressCode]

def compute := Maximum.build dimsCode stampCode

theorem checked : Checked Bit (fun x => Reduction.ArrayCode.keep x (compute x)) :=
  Maximum.checked dimsCode stampCode

theorem spec : ∃ C : ℕ, ∀ x, Maximum.State stamp x (dims x).2 (dims x).1 (compute x).1 ∧
    (compute x).2 ≤ C*((dims x).1+1) := Maximum.spec dimsCode stampCode

theorem index_div (j : ℕ) (hi : i < spines k) : index k j i / spines k = j := by
  have pos : 0 < spines k := (Nat.zero_le _).trans_lt hi
  rw [index,Nat.mul_comm j,Nat.mul_add_div pos,Nat.div_eq_of_lt hi,Nat.add_zero]

theorem index_mod (j : ℕ) (hi : i < spines k) : index k j i % spines k = i := by
  rw [index,Nat.mul_comm j,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

theorem inside (hj : j < t) (hi : i < cap) : office cap j i < t*cap := by
  have l := Nat.mul_le_mul_right cap hj
  rw [Nat.succ_mul] at l
  unfold office
  omega

theorem unique {u v : ℕ} (a : i < cap) (b : v < cap)
    (eq : office cap j i = office cap u v) : j = u ∧ i = v := by
  have js : j = u := by
    rcases lt_trichotomy j u with l|e|g
    · have := inside l a
      unfold office at *
      omega
    · exact e
    have := inside g b
    unfold office at *
    omega
  subst u
  exact ⟨rfl,Nat.add_left_cancel eq⟩

end GMP.Near.Markers.Anchors

/-! # Physical address of one recorded cell -/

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

namespace PeakScan

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts


def lane : Scene.Day.Cell k → ℕ
  | .inl (c,z) => 2*z.val+c.val
  | .inr _ => 2*k

theorem lane_lt (u : Scene.Day.Cell k) : lane u < spines k := by
  rcases u with ⟨c,z⟩|t <;> simp only [lane,spines] <;> omega

theorem lane_all (hj : j < spines k) : ∃ u : Scene.Day.Cell k, lane u = j := by
  unfold spines at hj
  by_cases c : j = 2*k
  · exact ⟨.inr (),c.symm⟩
  refine ⟨.inl (⟨j%2,by omega⟩,⟨j/2,by omega⟩),?_⟩
  dsimp only [lane]
  omega

def position (j : ℕ) (u : Scene.Day.Cell k) := Anchors.index k j (lane u)

theorem pos_lt (hj : j < w) (u : Scene.Day.Cell k) : position j u < w*spines k :=
  Anchors.inside hj (lane_lt u)

theorem all (lt : i < w*spines k) : ∃ j < w, ∃ u : Scene.Day.Cell k, position j u = i := by
  have pos : 0 < spines k := Nat.succ_pos _
  have le := (Nat.div_lt_iff_lt_mul pos).mpr lt
  obtain ⟨u,eq⟩ := lane_all (Nat.mod_lt i pos)
  exact ⟨_,le,u,by rw [position,Anchors.index,eq,Nat.mul_comm,Nat.div_add_mod]⟩

def archive (h : FrozenChart G s t k a) (out : Axis.Tape) (w : ℕ) : Anchors.Archive :=
  ((Tree.capacity n m,k,w),out,h.pack.1.1)

theorem left (j : ℕ) (y : Anchors.Archive)
    (hk : y.1.2.1 = k) (z : Fin k) (c : Fin 2) :
    Anchors.address (y,position j (.inl (c,z))) =
      (Axis.atSide (Axis.lookup (y.2.1,k+1,j,z.val)).1 c).1 := by
  have hi := lane_lt (Sum.inl (c,z))
  have d : (2*z.val+c.val)/2=z.val := by omega
  have s : (2*z.val+c.val)%2=c.val := by omega
  have bound : 2*z.val+c.val ≠ 2*k := by omega
  simp only [Anchors.address,hk,position,index_div j hi,index_mod j hi]
  simp only [lane,d,s,bound,
    decide_false,Bool.false_or,decide_eq_true_eq]
  fin_cases c <;> rfl

theorem center (j : ℕ) (y : Anchors.Archive) (hk : y.1.2.1 = k) :
    Anchors.address (y,position j (.inr () : Scene.Day.Cell k)) =
      (Axis.atSide (Axis.lookup (y.2.1,k+1,j,k)).1 1).1 := by
  have hi := lane_lt (.inr () : Scene.Day.Cell k)
  have e : 2*k/2=k := by omega
  simp only [Anchors.address,hk,position,index_div j hi,index_mod j hi]
  simp only [lane,e,decide_true,Bool.true_or,
    ↓reduceIte]
  rfl

end PeakScan
end GMP.Panels.FrozenChart

/-! # The key and step read by the pass -/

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

namespace PeakScan

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts


theorem exactAt (log : T.Recorded w out) (hj : j < w) (u : Scene.Day.Cell k) :
    Anchors.address (archive h out w,position j u) =
      (pick (T.rows j) u).val := by
  rcases u with ⟨c,z⟩|⟨⟩
  · rw [left (k := k) j (archive h out w) rfl z c]
    exact ((log.exactAt j hj z.val (by omega)).top c).1
  rw [center (k := k) j (archive h out w) rfl]
  exact ((log.exactAt j hj k (Nat.lt_succ_self _)).top 1).1

def owner (h : FrozenChart G s t k a) : h.Group → ℕ
  | .inl J => h.topID J
  | .inr _ => 0

theorem bound (h : FrozenChart G s t k a) (g : h.Group) : owner h g < Tree.capacity n m := by
  cases g
  · exact GMP.Search.Names.bound _
  dsimp only [owner]
  unfold Tree.capacity
  omega

theorem implies {g : h.Group} (eq : owner h g = h.topID J) : g = .inl J := by
  cases g
  · exact congrArg Sum.inl (h.id_inj eq)
  exact ((h.id_pos J).ne eq).elim

theorem details {r : Row n m} {u : h.Draft} (printed : h.unpack r = some (.inr u)) :
    district (h.word r) = owner h u.group ∧
      (∀ J, u.group = .inl J → (h.word r).step = u.step) := by
  obtain ⟨J | p,i,key,on,slot⟩ := u
  · have ⟨kind,shell,step,_⟩ := h.shell_info on slot printed
    rw [district,ite_eq_right (not_lt.mpr kind),shell]
    exact ⟨rfl,fun _ _ => step⟩
  rw [district,h.word_of printed,h.record_kind]
  exact ⟨rfl,fun _ eq => by contradiction⟩

theorem fields (log : T.Recorded w out) (hj : j < w)
    (Y : ((T.spot j).view ε).Day (T.rows j)) (u : Scene.Day.Cell k) :
    Maximum.key Anchors.stamp (archive h out w) (position j u) =
      office (Tree.capacity n m) j (owner h (Y.sheet.slot u).group) ∧
      (∀ J, (Y.sheet.slot u).group = .inl J →
        Maximum.score Anchors.stamp (archive h out w) (position j u) = (Y.sheet.slot u).step) := by
  have info := details (Y.pick_read u)
  simp only [Maximum.key,Maximum.score,Anchors.stamp,exactAt log hj]
  have a : position j u / spines k = j := index_div j (lane_lt u)
  exact ⟨congrArg₂ (office (Tree.capacity n m)) a info.1,info.2⟩

end PeakScan
end GMP.Panels.FrozenChart

/-! # A maximum in the physical register is the new terminal -/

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

namespace PeakScan

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts


def Complete (h : FrozenChart G s t k a) (out : Axis.Tape) (w : ℕ) (s₀ : Cost.Sparse) :=
  Maximum.State Anchors.stamp (archive h out w) (w*Tree.capacity n m) (w*spines k) s₀

def stored (s₀ : Cost.Sparse) (h : FrozenChart G s t k a) (j : ℕ) (J : h.Peak) :=
  Near.Geo.read (s₀,office (Tree.capacity n m) j (h.topID J))

theorem recover (flight : T.Travels ε B ℓ) (log : T.Recorded ℓ.time out)
    (hj : j < ℓ.time) (Y : ((T.spot j).view ε).Day (T.rows j))
    (hi : i < ℓ.time*spines k)
    (key : Maximum.key Anchors.stamp (archive h out ℓ.time) i =
      office (Tree.capacity n m) j (h.topID J)) :
    ∃ u, i = position j u ∧ (Y.sheet.slot u).group = .inl J := by
  obtain ⟨p,hp,v,rfl⟩ := all hi
  obtain ⟨Z,_⟩ := flight.step p hp
  rw [(fields log hp Z v).1] at key
  obtain ⟨rfl,_⟩ := Anchors.unique (bound h _) (GMP.Search.Names.bound _) key
  have aligned : owner h (Y.sheet.slot v).group = h.topID J := by
    have eq : Z = Y := Subsingleton.elim _ _
    subst Z
    exact Nat.add_left_cancel key
  exact ⟨v,rfl,implies aligned⟩

theorem greatest (flight : T.Travels ε B ℓ) (log : T.Recorded ℓ.time out)
    (ok : Complete h out ℓ.time s₀)
    (hj : j < ℓ.time) (Y : ((T.spot j).view ε).Day (T.rows j))
    (u : Scene.Day.Cell k) (grp : (Y.sheet.slot u).group = .inl J) :
    ∃ v, stored s₀ h j J = position j v+1 ∧ (Y.sheet.slot v).group = .inl J ∧
      (Y.sheet.slot u).step ≤ (Y.sheet.slot v).step := by
  have fields₁ := fields log hj Y u
  have addr := fields₁.1
  rw [grp] at addr
  have mem : office (Tree.capacity n m) j (h.topID J) < ℓ.time*Tree.capacity n m :=
    Anchors.inside hj (GMP.Search.Names.bound _)
  obtain ⟨i,hi,cell,which,score⟩ := Maximum.State.select ok mem (pos_lt hj u) addr
  obtain ⟨v,rfl,gv⟩ := recover flight log hj Y hi which
  rw [fields₁.2 _ grp,(fields log hj Y v).2 _ gv] at score
  exact ⟨v,cell,gv,score⟩

end PeakScan
end GMP.Panels.FrozenChart

/-! # Computing the anchor used when a new boundary name is needed -/

namespace GMP.Near.Markers.Anchors

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Shell

variable {cap k t j i : ℕ} {out : Axis.Tape} {a : Array Meta} {s : Sparse}


abbrev Journal := Archive × Sparse
abbrev Position := ℕ × ℕ × ℕ

def line (k j d b : ℕ) := index k j (2*(d-1)+b)
def terminal (z : Journal × Position) :=
  let i := line z.1.1.1.2.1 z.2.1 z.2.2.1 z.2.2.2
  let p := (stamp (z.1.1,i)).1
  let l := Geo.read (z.1.2,p)
  let u := l-1
  let r := address (z.1.1,u)
  r/2

def terminalCode : Formula Bit terminal := by
  fixed_formula [stampCode,Geo.readFormula,addressCode]

end GMP.Near.Markers.Anchors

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

namespace PeakScan

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts


theorem tallest (flight : T.Travels ε B ℓ) (log : T.Recorded ℓ.time out)
    (ok : Complete h out ℓ.time s₀) (hj : j < ℓ.time)
    (Y : ((T.spot j).view ε).Day (T.rows j))
    (u : Scene.Day.Cell k) (grp : (Y.sheet.slot u).group = .inl J)
    (used : 0 < ((T.spot j).next Y).count (.inl J)) :
    Anchors.address (archive h out ℓ.time,stored s₀ h j J-1)/2 =
      num (((T.spot j).next Y).anchor J used) := by
  let A := T.spot j
  have lo := A.slot_lower Y.relabel.1 u
  have hi := A.slot_upper Y.relabel.1 u
  rw [grp] at lo hi
  obtain ⟨w,g,_,e⟩ := A.new_head Y.relabel.1 (lo.trans_le hi)
  obtain ⟨v,pos,gv,score⟩ := greatest flight log ok hj Y w g
  have top := A.slot_upper Y.relabel.1 v
  rw [gv] at top
  have last := A.last_key Y v gv (top.antisymm (e ▸ score)) used
  have label := h.terminal_name (Y.pick_read v) gv last
  rw [pos,Nat.add_sub_cancel,exactAt log hj]
  change firstName (pick (T.rows j) v).val = 2*num (((T.spot j).next Y).anchor J used) at label
  unfold firstName at label
  omega

theorem window (flight : T.Travels ε B ℓ) (log : T.Recorded ℓ.time out)
    (ok : Complete h out ℓ.time s₀) (hj : j < ℓ.time)
    (Y : ((T.spot j).view ε).Day (T.rows j)) {β : Fin 2}
    (needs : (T.spot j).SideNeeds Y d i β) :
    h.MarkerAt d i ∧ ∃ x ∈ h.members i,
      Anchors.terminal ((archive h out ℓ.time,s₀),j,d,β.val) = num x := by
  obtain ⟨z,J,rfl,grp,w⟩ := needs
  let u : Scene.Day.Cell k := .inl (β,z)
  have eq := (fields log hj Y u).1
  have gu : (Y.sheet.slot u).group = .inl J := grp
  rw [gu] at eq
  refine ⟨w.mark,_,w.holds,?_⟩
  have cell : (Anchors.stamp (archive h out ℓ.time,
      Anchors.line k j (z.val+1) β.val)).1 = office (Tree.capacity n m) j (h.topID J) := eq
  simp only [Anchors.terminal,show (archive h out ℓ.time).1.2.1 = k from rfl,cell]
  exact tallest flight log ok hj Y u grp w.used

end PeakScan
end GMP.Panels.FrozenChart
