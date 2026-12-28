import GMP.Plugs.Ports
import GMP.Mutual.Exit
import GMP.Panels.Priming

/-!
# Turning the result of the cofactor calculation into two input names

Discard any output name outside the original coordinates. This also
covers the case in which the two returned units cancel each other.
-/

namespace GMP.Plugs

open GMP.Search GMP.Trail GMP.Panels GMP.Panels.Commit GMP.Cost GMP.Near.Fixed GMP.Shell
open GMP.Structures.Generation

variable {k m n j c d : ℕ} {L : Library} {A : Array Meta}

def clamp (n m i : ℕ) := if i ≤ 2*m+n then i else 0
def restrict (z : (ℕ × ℕ) × Units) : Units :=
  (clamp z.1.1 z.1.2 z.2.1,clamp z.1.1 z.1.2 z.2.2)

def restrictCode : Formula Bit restrict := by fixed_formula

end GMP.Plugs

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

theorem limit_iff (x : Node n m) : num x ≤ 2*m+n ↔ h.major x := by
  rcases x with v|z|⟨l,c⟩
  · exact iff_of_true ((Tree.inputId_bounds v).2.trans (Nat.le_add_right _ _)) trivial
  · exact iff_of_true (Tree.rootId_bounds m z).2 trivial
  change 2*m+n+2*l.val+c.toNat+1 ≤ 2*m+n ↔ False
  rw [iff_false]
  omega

theorem restrained (i : ℕ) : h.Primary (Plugs.clamp n m i) := by
  unfold Plugs.clamp
  split
  · next lim =>
    by_cases nil : i = 0
    · exact .inl nil
    have eq : num (Names.decode n m i) = i :=
      num_decode (Nat.pos_of_ne_zero nil) (by unfold Tree.capacity; omega)
    exact .inr ⟨_,eq,(h.limit_iff _).mp (by rw [eq]; exact lim)⟩
  exact .inl rfl

theorem clamp_unit (x : Node n m) (i : ℕ) :
    unitOf (Plugs.clamp n m i) x = if h.major x then unitOf i x else 0 := by
  rw [← h.limit_iff x]
  by_cases eq : i = num x
  · subst i
    unfold Plugs.clamp
    split
    · rfl
    exact unitOf_zero _
  simp only [Plugs.clamp,unitOf]
  have := positive x
  split_ifs <;> first | rfl | omega

theorem restrict_column (c : Units) (eq : h.readUnits c = C)
    (on : ∀ v, C v ≠ 0 → h.major v) :
    h.Shows (Plugs.restrict ((n,m),c)) C := by
  refine ⟨h.restrained _,h.restrained _,?_⟩
  funext v
  change C v = unitOf (Plugs.clamp n m c.1) v + unitOf (Plugs.clamp n m c.2) v
  rw [h.clamp_unit,h.clamp_unit]
  split
  · exact congrFun eq.symm v
  next off => rw [add_zero]; exact not_not.mp (mt (on v) off)

theorem real_output (run : Change.Lineage G.matrix s t h.code)
    (sc : h.scanned J j x) (pos : 0 < j)
    (c : Units) (val : ∀ v, unitOf c.1 v + unitOf c.2 v = h.lifted J.val (h.active J.val x) v) :
    h.Shows (Plugs.restrict ((n,m),c)) (h.stencil (h.exitAt J j x true)) := by
  rw [h.exit_stencil run sc pos,exposure,ite_eq_left rfl,h.visible_coefficients run]
  apply h.restrict_column c (funext val)
  intro y nz
  obtain ⟨v,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  have mv := (mem_inter.mp (h.projection (left_ne_zero_of_mul hit)).2.1).1
  exact h.glyph_major (.inl (h.member_known (h.peak J).1.1 mv)) (glyph_uses (right_ne_zero_of_mul hit))

end GMP.Panels.FrozenChart

/-!
# Three fixed addresses

An actual exit needs the temporary record. Its opposite entrance
uses the ordinary record, even at the same address. Virtual probes
are always read directly. Two comparisons suffice when no record
is repeated, and equal addresses may safely share a record.
-/

namespace GMP.Plugs

open GMP.Search GMP.Trail GMP.Panels GMP.Panels.Commit GMP.Cost GMP.Near.Fixed GMP.Shell
open GMP.Structures.Generation

variable {k m n j c d : ℕ} {L : Library} {A : Array Meta}

abbrev Cache := (Spot × Units) × (Spot × Units) × Units

def matchesName (a : Spot) (i : ℕ) := a.1 && decide (a.2 = i)

def cached (r : Cache) (i : ℕ) :=
  if matchesName r.1.1 i then r.1.2
  else if matchesName r.2.1.1 i then r.2.1.2
  else r.2.2

def preload (a : Meta) (x : Spot) := x.1 && decide (a.kind = 3)

def select (z : (Record × Cache) × Bool × Spot) : Units :=
  let i := z.2.2.2
  let a := Meta.readAt z.1.1.1 i
  if preload a z.2.2 && leaves a z.2.1 i then cached z.1.2 i
  else access (z.1.1,z.2.1,i)

def selectCode : Formula Bit select := by fixed_formula [accessCode]

end GMP.Plugs

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta

abbrev Flag (n m : ℕ) := Commit.Index (numRows n m)
variable {T : Plugs.Cache} {o u₁ u₂ u₃ : Flag n m}
  {a₁ a₂ a₃ : Plugs.Units} {F : Commit.Face (Flag n m)}

def TrueExit (r : Row n m) (w : Units) :=
  ∀ (J : h.Peak) (j : ℕ) (x : Node n m)
    (t : h.present (.inl J) j) (sc : h.scanned J j x),
    h.unpack r = some (.inr ⟨.inl J,j,some x,t,sc⟩) →
      h.Shows w (h.stencil (h.exitAt J j x true))

def Scheduled (o : Flag n m) (w : Units) :=
  o.1 = true → h.TrueExit o.2 w

def Cached (F : Commit.Face (Flag n m)) (T : Plugs.Cache) :=
  ∀ o : Flag n m, Preloaded F o → h.Scheduled o (cached T o.2.val)

theorem cached_slots (x : h.Scheduled u₁ a₁) (y : h.Scheduled u₂ a₂)
    (z : h.Scheduled u₃ a₃) (l : ℕ) (f : Bool) :
    h.Cached (l,f,u₁,u₂,u₃) ((address u₁,a₁),(address u₂,a₂),a₃) := by
  intro o pre real
  simp only [cached,matchesName,address,Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj]
  split
  · next hit => rw [← hit.2]; exact x hit.1
  split
  · next hit => rw [← hit.2]; exact y hit.1
  next ny =>
    rename_i nx
    rcases pre with no|rfl|rfl|rfl
    · exact (Bool.false_ne_true (no.symm.trans real)).elim
    · exact (nx ⟨real,rfl⟩).elim
    · exact (ny ⟨real,rfl⟩).elim
    exact z real

theorem real_cache (v : h.TrueExit r p₁) (hard : 3 ≤ (h.word r).kind) (b : Bool) :
    if (h.word r).kind = 3 ∧ leaves (h.word r) b r.val = true then
      h.Shows p₁ (h.stencil (h.socket b (h.realToken r)))
    else h.socket b (h.realToken r) = h.socket b (h.token r) := by
  obtain ⟨J,j,⟨q,copy,eq,live⟩⟩ := h.shell_at hard
  have read := (congrArg h.unpack eq).symm.trans (h.loc_read live copy)
  have code : (h.word r).kind = h.species (.inr ⟨.inl J,j,q,live.1,copy⟩) := by
    rw [h.word_of read,h.record_kind]
  rw [h.socket_at read b (h.real_row r),h.socket_at read b (e := h.token r) rfl,
    h.real_encoding read]
  rcases q with _|x
  · change (h.word r).kind = 4 at code
    rw [ite_eq_right (by omega)]
    split <;> rfl
  change (h.word r).kind = 3 at code
  by_cases side : leaves (h.word r) b r.val = true
  · rw [ite_eq_left ⟨code,side⟩,ite_eq_left side]
    exact v J j x live.1 copy read
  rw [ite_eq_right (fun h => side h.2),ite_eq_right side,ite_eq_right side]

end GMP.Panels.FrozenChart

/-!
# The scalar stencil lookup at a preloaded address
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta
attribute [local irreducible] pack

variable {T : Plugs.Cache} {o : Flag n m} {F : Commit.Face (Flag n m)}

theorem flagged (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (loaded : h.Scheduled o (cached T o.2.val)) (on : h.allocatedRow o.2)
    (b : Bool) (shape : b = false → 0 < h.rank o.2) :
    h.Shows (Plugs.select (((h.pack.1.1,S),T),b,address o))
      (h.stencil (h.socket b (h.namesAt.atFlag o))) := by
  have normal := h.virtual_access lib stored on b shape
  rcases o with ⟨f,r⟩
  have wordAt : readAt h.pack.1.1 r.val = h.word r := rfl
  cases f
  · exact normal
  simp only [Plugs.select,Plugs.preload,address,wordAt,Bool.and_eq_true,decide_eq_true_eq,
    true_and,Names.atFlag,namesAt,ite_true]
  by_cases hard : 3 ≤ (h.word r).kind
  · have q := h.real_cache (loaded rfl) hard b
    split
    · next yes => exact (ite_eq_left yes).mp q
    next no =>
      have eq := (ite_eq_right no).mp q
      rw [eq]
      exact normal
  rw [ite_eq_right (by omega),realToken,ite_eq_left (Nat.lt_of_not_ge hard)]
  exact normal

theorem flagged_at (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (page : h.Cached F T) (hit : Preloaded F o)
    (on : h.allocatedRow o.2) (b : Bool) (shape : b = false → 0 < h.rank o.2) :
    h.Shows (accessCode.run ((h.pack.1.1,S),b,o.2.val)).1
      (h.stencil (h.socket b (h.token o.2))) ∧
    h.Shows (selectCode.run (((h.pack.1.1,S),T),b,address o)).1
      (h.stencil (h.socket b (h.namesAt.atFlag o))) := by
  rw [accessCode.value,selectCode.value]
  exact ⟨h.virtual_access lib stored on b shape,h.flagged lib stored (page o hit) on b shape⟩

end GMP.Panels.FrozenChart
