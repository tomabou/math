import GMP.Panels.Direction.Incidence
import GMP.Bands.Level
import GMP.Repairs.Ordinary

/-!
# The two heads of a difference

The two current physical units have a common live witness. If their
predecessor is internal, all witnesses of either one are of the shell
color. At the entrance, both witness sets coincide with the true live
support of the first step. This is the color identity H2.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


theorem expand_low (h : FrozenChart G s t k a) : LowExpansion h := by
  intro J x j sc pres le
  have ok : h.readyAt (.inl J) j false := ⟨pres,by simp⟩
  have q : h.copy (.inl J) j (some x) := sc
  have desc : h.descending (.inl J) j false := ⟨le.trans (Nat.le_succ _),rfl⟩
  change h.stencil (h.lowerFace (h.loc (.inl J) j false (some x)) false) = _
  rw [h.lower_at ok q false,south,ite_eq_left desc,h.standard_signal]
  change h.stencil (h.outlet (.inl J) j (h.unitBasis x)) = _
  rw [h.switch_stencil sc pres.2.1,h.low_basis,atom_image]
  rw [altitude,h.peak_birth] at le
  exact sc.2.2.trans_le le

theorem socket_mouth (eq : h.terminalShell (h.socket b (h.token r)) = some J) :
    h.Mouth J r := by
  rcases read : h.unpack r with _|z|u
  · cases b <;> simp [socket,token,lowerPort,lowerFace,upperPort,upper,read,terminalShell] at eq
  · cases b <;> simp [socket,token,lowerPort,lowerFace,upperPort,upper,read,terminalShell,supply] at eq
  refine ⟨u,read,?_⟩
  rw [h.socket_at read b (e:=h.token r) rfl] at eq
  cases grp : u.group with
  | inl K =>
    suffices K = J by rw [this]
    rw [grp] at eq
    split at eq <;> exact Option.some.inj eq
  | inr p =>
    rw [grp] at eq
    split at eq <;> cases eq

theorem clear_below (on : B.sense false r) :
    h.suspended r = false ↔ Below h r := by
  constructor
  · intro lo J i hi
    have eq := (h.crest_iff (B.known on)).mpr hi.1
    exact hi.2.2 (h.ordinary_at (B.known on) lo eq).2
  intro clear
  by_contra! ne
  obtain ⟨J,hi⟩ := h.hung_at (B.known on) (by simpa using ne)
  exact clear J _ hi

theorem ordinary_low (on : B.sense false r) (lo : h.suspended r = false) (mouth : h.Mouth J r) :
    h.Low J (h.rank r-1) r := by
  obtain ⟨pos,des⟩ := h.ordinary_at (B.known on) lo ((h.crest_iff (B.known on)).mpr mouth)
  exact ⟨mouth,by omega,des⟩

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


theorem Admitted.stable (on : B.Admitted false c) (lib : Valid h L) :
    B.AtRest c :=
  ⟨on.unused,on.offset_nil,fun _ q => on.misses lib q⟩

theorem Admitted.shield (on : B.Admitted false c) (q : h.ordinarySignal c x ≠ 0) :
    B.Shielded x := by
  rcases B.signal_area on.unused q with e|⟨J,name,eq⟩
  · exact .inr ⟨e.1,e.2.1⟩
  exact .inl fun _ mz e => (hits_peak (J:=J) mz (e.symm.trans eq)).ne' (on.loose rfl J name)

theorem exterior_ne (major : h.major x) (ext : h.ExteriorPosition x) :
    t.block x ≠ h.bud J.val := by
  intro eq
  have hi := h.peak J
  have ex := ((h.in_block hi).mp eq).resolve_left (ext J.val hi)
  exact h.major_dummy ⟨_,(h.split hi.1.1).1,.inr ex⟩ major

theorem at_shell_of_signal (on : B.Admitted false c) (q : h.ordinarySignal c x ≠ 0)
    (e : t.block x = h.bud J.val) : h.terminalShell c = some J := by
  rcases B.signal_area on.unused q with pat|⟨K,name,eq⟩
  · exact (exterior_ne (J:=J) pat.1 pat.2.1 e).elim
  have same : K = J := h.id_inj (congrArg num (eq.symm.trans e))
  exact same ▸ name

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


structure Ordinary (B : h.Bag) (r : Row n m) : Prop where
  live : B.Alive r
  low : h.rank r ≤ k
  plain : h.suspended r = false

noncomputable def face (h : FrozenChart G s t k a) (r : Row n m) :=
  h.stencil (h.lowerPort (h.token r))

def reads (B : h.Bag) (x : Node n m) (r : Row n m) :=
  atom x ⬝ᵥ B.current *ᵥ face h r ≠ 0

def census (B : h.Bag) (x : Node n m) (d : ℕ) (r : Row n m) :=
  h.rank r = d ∧ B.Ordinary r ∧ B.reads x r

namespace Ordinary

theorem on (q : B.Ordinary r) : B.sense false r := Alive.on q.live

theorem admitted (q : B.Ordinary r) : B.Admitted false (h.lowerPort (h.token r)) :=
  B.admit_socket (e:=h.token r) rfl q.on true (by simp)

theorem color (q : B.Ordinary r) (name : h.crest r = h.topID J) :
    B.tint r = B.tone J :=
  Alive.color_low q.live (ordinary_low q.on q.plain ((h.crest_iff (B.known q.on)).mp name))

theorem out (q : B.Ordinary r) (low : h.rank r ≤ h.base J.val) :
    h.crest r ≠ h.topID J := by
  intro name
  have lo := ordinary_low q.on q.plain ((h.crest_iff (B.known q.on)).mp name)
  have cap := low_min lo
  have eq := lo.2.1
  omega

theorem away (q : B.Ordinary r) (name : h.crest r ≠ h.topID J)
    (x : Node n m) (nz : h.ordinarySignal (h.lowerPort (h.token r)) x ≠ 0) :
    t.block x ≠ h.bud J.val :=
  fun eq => name ((h.crest_iff (B.known q.on)).mpr
    (socket_mouth (b:=true) (at_shell_of_signal q.admitted nz eq)))

end Ordinary

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


namespace Started

theorem first (start : B.Started (.inl J)) :
    B.Alive (firstRow J) ∧ h.Low J (h.base J.val) (firstRow J) := by
  obtain ⟨_,_,lo⟩ := start.first_low
  exact ⟨start.low (first_valid lo),first_valid lo⟩

theorem odd (start : B.Started g) : h.odd g := by
  obtain ⟨_,_,u,_,rfl,_⟩ := start
  exact u.live.1

theorem zero (start : B.Started (.inl J)) : B.count (.inl J) = 0 :=
  within_mouth (Alive.on start.first.1) start.first.2.1

theorem front_open (start : B.Started (.inl J)) : ¬B.Latched (firstRow J) := by
  have e := (B.earlier (Alive.on start.first.1) start.first.2.2.1).mpr
  obtain ⟨u,_,_,eq,tg,_⟩ := h.low_labels start.first.2
  have step : u.step = 1 := Nat.add_left_cancel eq
  intro closed
  have hit := e closed
  simp [tg,step,Contact.late] at hit

theorem front_signal (start : B.Started (.inl J)) :
    h.stencil (h.upperPort (h.token (firstRow J))) = glyph (h.code (h.bud J.val)) := by
  obtain ⟨u,read,eq,step,_⟩ := h.low_labels start.first.2
  have a := Scene.top_inlet (e:=h.token (firstRow J)) read start.first.2.2.2
  rw [a,eq,show u.step = 1 from Nat.add_left_cancel step,stencil_first]
  rfl

theorem front_equation (lib : Valid h L) (start : B.Started (.inl J))
    (ord : B.Ordinary r) (grade : h.rank r = h.base J.val) :
    (B.view false).virtual.A (firstRow J) r =
      glyph (h.code (h.bud J.val)) ⬝ᵥ B.current *ᵥ face h r := by
  have first := start.first
  have apart : h.Apart (firstRow J) r := by
    right
    rw [(h.crest_iff (B.known (Alive.on first.1))).mpr first.2.1]
    exact ord.out grade.le
  have lev := first.2.2.1.trans (congrArg Nat.succ grade.symm)
  rw [B.material lib (Alive.on first.1) ord.on lev ord.plain start.front_open apart,
    start.front_signal]
  rfl

theorem lower (start : B.Started (.inl J)) (sc : h.scanned J j x) (pos : 0 < j)
    (low : h.level x ≤ k) :
    ∃ r, B.Ordinary r ∧ h.rank r = h.level x ∧ face h r = glyph (h.code x) := by
  have pres : h.present (.inl J) j := ⟨start.odd,pos,h.scan_bound sc⟩
  have le : h.altitude (.inl J) j ≤ k := by
    rw [altitude,h.peak_birth,← sc.2.2]
    exact low
  obtain ⟨left,grade⟩ := scanned_low sc pres le
  have live := start.low left
  exact ⟨_,⟨live,grade.trans_le low,(clear_below (Alive.on live)).mpr (below_low left)⟩,
    grade,expand_low h sc pres le⟩

end Started

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


theorem face_age (h : FrozenChart G s t k a) (r : Row n m) :
    h.age (h.lowerPort (h.token r)) = h.rank r := h.lower_age r false

namespace Held

open Direction

theorem contact (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (start : B.Started (.inl J)) (ne : h.level v ≠ h.base J.val)
    (ord : B.Ordinary r) (grade : h.rank r = h.level v)
    (label : face h r = glyph (h.code v)) : B.census x (h.level v) r := by
  refine ⟨grade,ord,?_⟩
  have eq := (face_age h r).trans grade
  have same := a.unchanged lib book start.zero (ord.admitted.stable lib)
    eq.le (fun _ => ne)
  change atom x ⬝ᵥ B.current *ᵥ face h r = atom x ⬝ᵥ h.K0 *ᵥ face h r at same
  rw [reads,same,label]
  exact anchor_hit book a.anchor

theorem color (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (start : B.Started (.inl J)) (ne : h.level v ≠ h.base J.val)
    (hit : B.census x (h.level v) r) :
    B.tint r = B.tone J := by
  obtain ⟨grade,ord,see⟩ := hit
  apply ord.color
  by_contra away
  have eq := (face_age h r).trans grade
  have same := a.exterior lib book start.zero (ord.admitted.stable lib) eq (ord.away away)
  rw [ite_eq_right ne] at same
  exact see same

theorem entrance (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (start : B.Started (.inl J)) (eq : h.level v = h.base J.val) :
    B.census x (h.level v) = Direction.incoming (B.view false).virtual (firstRow J) := by
  have iff {r : Row n m} (ord : B.Ordinary r) (grade : h.rank r = h.level v) :
      B.reads x r ↔ (B.view false).virtual.A (firstRow J) r ≠ 0 := by
    have bound := grade.trans eq
    have same := a.exterior lib book start.zero (ord.admitted.stable lib)
      ((face_age h r).trans grade) (ord.away (ord.out bound.le))
    rw [ite_eq_left eq] at same
    rw [start.front_equation lib ord bound]
    exact not_congr (Iff.of_eq (congrArg (· = 0) same))
  funext r
  apply propext
  constructor
  · rintro ⟨grade,ord,see⟩
    exact ⟨ord.live,(iff ord grade).mp see⟩
  intro hit
  have grade : h.rank r = h.level v :=
    (Direction.incoming_level (B:=(B.view false).virtual) (x:=firstRow J) (d:=h.base J.val) start.first.2.2.1 hit).trans eq.symm
  have clear : B.Clear (firstRow J) := fun _ _ hi =>
    ((below_low start.first.2) _ _ hi).elim
  have ord : B.Ordinary r :=
    ⟨hit.1,(grade.trans eq).trans_le (h.start_le (h.peak J)).le,B.no_private clear hit.2⟩
  exact ⟨grade,ord,(iff ord grade).mpr hit.2⟩

end Held

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


abbrev Dye (n m : ℕ) := Direction.Name (numRows n m)

/-- The supports of the two units of a difference have a common witness.
A color can come either from two monochromatic sets or from identical
supports inheriting the name of a single external input. -/
structure Agreement (B : h.Bag) (x y : Node n m) (d : ℕ) (g : Dye n m) : Prop where
  both : ∃ r, B.census x d r ∧ B.census y d r
  left : Direction.chi (B.view false).virtual d (B.census x d) = g
  right : Direction.chi (B.view false).virtual d (B.census y d) = g
  shared : B.census x d = B.census y d ∨
    Four.Mono B.tint (B.census x d) g ∧ Four.Mono B.tint (B.census y d) g

theorem agree (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (b : Held h O J y v) (start : B.Started (.inl J)) (low : h.level v ≤ k) :
    B.Agreement x y (h.level v) (B.tone J) := by
  by_cases eq : h.level v = h.base J.val
  · have l := a.entrance lib book start eq
    have r := b.entrance lib book start eq
    have grade : h.rank (firstRow J) = h.level v + 1 := by
      rw [eq,start.first.2.2.1]
    have name := (Direction.gamma_step (B:=(B.view false).virtual) (x:=firstRow J)
      (d:=h.level v) grade).symm
    obtain ⟨w,hit⟩ := Direction.incoming_has start.first.1 (d:=h.level v) grade
    refine ⟨⟨w,?_,?_⟩,?_,?_,.inl (l.trans r.symm)⟩
    · rw [l]; exact hit
    · rw [r]; exact hit
    · rw [l]; exact name
    rw [r]; exact name
  obtain ⟨_,j,pos,sc⟩ := a.inside lib book eq
  obtain ⟨w,ord,grade,sig⟩ := start.lower sc pos low
  have l := a.contact lib book start eq ord grade sig
  have r := b.contact lib book start eq ord grade sig
  have lm : Four.Mono B.tint (B.census x (h.level v)) (B.tone J) :=
    fun _ => a.color lib book start eq
  have rm : Four.Mono B.tint (B.census y (h.level v)) (B.tone J) :=
    fun _ => b.color lib book start eq
  exact ⟨⟨w,l,r⟩,Direction.chi_mono ⟨w,l⟩ lm,Direction.chi_mono ⟨w,r⟩ rm,.inr ⟨lm,rm⟩⟩

end GMP.Panels.FrozenChart.Bag
