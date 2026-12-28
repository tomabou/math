import GMP.Contact.Present
import GMP.Refresh.Probe

/-!
# Original names cannot cross maximal blocks

First restrict the harmonic extension of a coordinate to a single
maximal block. All tip equations are preserved. The path formula
therefore rules out a label in another block. For second coordinates
we also use the chain of tip redirects from `Charted.tagged`.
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

open GMP.Shell.Meta GMP.Cost Plugs

variable
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

theorem mark_block (run : Change.Lineage G.matrix s t h.code) (major : h.major y)
    (hit : h.pathMark y x ≠ 0) :
    t.block x = t.block y := by
  let C := h.wave run major
  let P := (· = t.block x)
  have w := h.waveform run major
  have live : h.Carrier (h.chop P C) := by
    intro v nz
    apply h.wave_live major w
    simp only [chop,ite_ne_right_iff] at nz
    exact nz.2
  have kill : h.Killed C := fun _ me => h.reply_nil w me
  have vis := (h.mark_decomposes run major).2 _ hit
  have eq := h.recover run live (h.killed_chop P kill) vis
  have yes : P (t.block x) := rfl
  rw [chop,ite_eq_left yes] at eq
  by_contra ne
  have zero : h.majorPart (h.chop P C) = 0 := by
    funext v
    rw [majorPart]
    split
    · next real =>
      rw [chop]
      split
      · next keep =>
        have diff : y ≠ v := fun e => ne (e.symm ▸ Eq.symm keep)
        exact (show C v = h.majorPart C v from (ite_eq_left real).symm).trans
          ((congrFun (h.wave_part major w) v).trans (ite_eq_right diff))
      rfl
    rfl
  apply hit
  rw [h.mark_wave run major w,ite_eq_left vis]
  change C x = 0
  rw [eq,zero]
  simp

theorem first_mark (ok : Valid h L) (real : (config G.matrix s).real y = true)
    (first : (h.code x).1 = some y) :
    h.pathMark y x ≠ 0 := by
  obtain ⟨l,walk⟩ := ok.real real
  apply (ok.path_iff walk x).mpr
  obtain ⟨a,u,m⟩ : ∃ a u, l = (y,a)::u := by
    cases walk <;> exact ⟨_,_,rfl⟩
  subst l
  have eq := (h.codeForest ok.lineage).unique first (walk.item List.mem_cons_self)
  exact List.mem_map.mpr ⟨_,List.mem_cons_self,eq.symm⟩

theorem glyph_block (ok : Valid h L) (u : Physical.Uses (h.code x) y) :
    t.block x = t.block y := by
  cases active : t.known x with
  | false =>
    rw [h.physical.unknown x active,Physical.uses_unit] at u
    exact congrArg _ u
  | true =>
    have real := h.physical.origin x active y u
    obtain ⟨z,first,same⟩ : ∃ z, (h.code z).1 = some y ∧ t.block z = t.block x := by
      rcases u with a|b
      · exact ⟨x,a,rfl⟩
      obtain ⟨F,tag⟩ := Charted.tagged ok.lineage
      refine tag y (fun z => t.block z = t.block x) ?_ x b rfl
      intro e me _ z here hit
      have inside := (h.tips e me).2.1
      exact (inside _ (h.walls.own _ me)).symm.trans ((inside z hit).trans here)
    exact same.symm.trans
      (h.mark_block ok.lineage (h.primary _ real) (h.first_mark ok real first))

end GMP.Panels.FrozenChart

/-!
# An active probe can meet a changed coordinate only in its own shell

Exterior input positions and source rows keep their one-coordinate
form. Eligibility for such a row excludes its own name from the
cumulative pivot set.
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

open GMP.Shell.Meta GMP.Cost Plugs

variable
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

theorem unaltered (run : Change.Lineage G.matrix s t h.code) (major : h.major x)
    (outside : h.ExteriorPosition x) : glyph (h.code x) = atom x := by
  obtain ⟨f,ch⟩ := Charted.trace run
  funext y
  rw [h.coordinates ch (.inl major),ite_eq_left major]
  refine add_eq_left.mpr (sum_eq_zero ?_)
  intro e me
  apply mul_eq_zero_of_left
  apply Physical.zero
  intro hit
  obtain ⟨K,c,l,_⟩ := h.guarded.attached _ me
  obtain ⟨i,hi,sub⟩ := h.raw_outer c
  have eq := (h.walls.fence _ c e me l x hit).resolve_left (fun m => outside i hi (sub m))
  exact h.major_dummy ⟨e,me,.inr eq⟩ major

namespace Bag

variable {h} (B : h.Bag)

theorem direct_free (live : h.present (.inr p) j) (new : B.count (.inr p) < j)
    (b : Bool) : (.inl (p.val,b) : Node n m) ∉ B.U := by
  intro mem
  rcases mem_union.mp mem with q|d
  · exact B.no_direct live new (h.original_real.mp q)
  obtain ⟨_,_,eq⟩ := mem_image.mp d
  cases eq

theorem single_free (free : z₀ ∈ B.free) : unitRow m (2*m+n) z₀ ∉ B.U := by
  intro mem
  rcases mem_union.mp mem with q|d
  · obtain ⟨_,_,_,eq⟩ := h.original_iff.mp q
    cases eq
  obtain ⟨i,mi,eq⟩ := mem_image.mp d
  obtain rfl : i = z₀ := by simpa [unitRow] using eq
  exact (mem_sdiff.mp free).2 mi

theorem signal_area (l : B.Unused c₁) (nz : h.ordinarySignal c₁ x ≠ 0) :
    (h.major x ∧ h.ExteriorPosition x ∧ x ∉ B.U) ∨
    ∃ J : h.Peak, h.terminalShell c₁ = some J ∧ t.block x = h.bud J.val := by
  obtain ⟨q,eq,_,hit⟩ := h.signal_now nz
  cases l with
  | source z free =>
    cases eq
    change atom (unitRow m (2*m+n) z) x ≠ 0 at hit
    obtain rfl : unitRow m (2*m+n) z = x := by simpa [atom] using hit
    exact .inl ⟨trivial,fun _ hi => h.outside_source hi z,B.single_free free⟩
  | enter g j live new =>
    cases eq
    change atom (h.first g) x ≠ 0 at hit
    obtain rfl : h.first g = x := by simpa [atom] using hit
    rcases g with J|p
    · exact .inr ⟨J,rfl,(h.isBlock (h.peak J)).1⟩
    exact .inl ⟨trivial,fun _ hi => h.outside_pair p hi false,B.direct_free live new false⟩
  | leave e b new =>
    cases eq
    obtain ⟨J|p,j,q,t,c⟩ := e
    · have area : x ∈ h.members J.val :=
        h.encoding_scope (g := .inl J) (j := j) (q := q) (b := b) c hit
      exact .inr ⟨J,rfl,((h.mem_top (h.peak J)).mp area).1⟩
    obtain rfl : x = .inl (p.val,true) :=
      h.encoding_scope (g := .inr p) (j := j) (q := q) (b := b) c hit
    exact .inl ⟨trivial,fun _ hi => h.outside_pair p hi true,B.direct_free t new true⟩

theorem touched (ok : Valid h L) (l : B.Unused c₁) (nz : h.stencil c₁ x ≠ 0)
    (mem : x ∈ B.U) :
    ∃ J : h.Peak, h.terminalShell c₁ = some J ∧ x ∈ B.localPositions J := by
  obtain ⟨y,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  have vis := right_ne_zero_of_mul hit
  rcases B.signal_area l (left_ne_zero_of_mul hit) with ⟨major,ext,off⟩ | ⟨J,atJ,bloc⟩
  · rw [h.unaltered ok.lineage major ext] at vis
    obtain rfl : y = x := by simpa [atom] using vis
    contradiction
  exact ⟨J,atJ,(B.local_iff mem J).mpr ((h.glyph_block ok (glyph_uses vis)).symm.trans bloc)⟩

end Bag
end GMP.Panels.FrozenChart

/-!
# The current-tree formula under policy S

Both the offset vector and the restriction of the physical probe
to changed names vanish. The correction left over after the pivot
is entirely static.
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

open GMP.Shell.Meta GMP.Cost Plugs

variable
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

namespace Bag

variable {h} (B : h.Bag) {ε : Bool} {P₁ P₂ : Pole}
  {T : Plugs.Cache} {F : Commit.Face (Flag n m)} {o₁ o₂ : Flag n m}

theorem offset_used (nz : B.offset c₁ x ≠ 0) :
    ∃ J : h.Peak, h.terminalShell c₁ = some J ∧ x ∈ B.localPositions J := by
  rcases c₁ with _ | ⟨J|p,j,C⟩ | ⟨J|p,j,C⟩ | z
  · exact (nz rfl).elim
  · exact ⟨_,rfl,B.following_sub nz⟩
  · exact (nz rfl).elim
  · exact ⟨J,rfl,not_not.mp (fun no => nz (ite_eq_right no))⟩
  · exact (nz rfl).elim
  exact (nz rfl).elim

def Untouched (c : h.Terminal) :=
  ∀ J, h.terminalShell c = some J → B.count (inl J) = 0

namespace Admitted

variable {B}

theorem offset_nil (on : B.Admitted false c₁) : B.offset c₁ = 0 := by
  funext i
  by_contra hit
  obtain ⟨J,name,m⟩ := B.offset_used hit
  exact B.empty_peak (on.loose rfl J name) i m

theorem misses (on : B.Admitted false c₁) (lib : Valid h L) (nz : h.stencil c₁ x ≠ 0) :
    x ∉ B.U := by
  intro mem
  obtain ⟨J,name,m⟩ := B.touched lib on.unused nz mem
  exact B.empty_peak (on.loose rfl J name) x m

theorem lifted_stencil (on : B.Admitted false c₁) (lib : Valid h L) :
    B.lifted c₁ = h.stencil c₁ := by
  funext i
  rw [lifted,Refresh.mix,on.offset_nil]
  split
  next hit => exact (not_not.mp (mt (on.misses lib) (not_not.mpr hit))).symm
  rfl

theorem formula (l : B.Admitted false c₁) (r : B.Admitted false c₂) (lib : Valid h L)
    (tie : h.age c₁ + h.age c₂ = 2*k+1) :
    B.table c₁ c₂ = h.stencil c₁ ⬝ᵥ B.current *ᵥ h.stencil c₂ +
      (h.plate c₁ c₂ + h.rawProduct c₁ c₂) := by
  rw [B.evaluated lib.lineage l.unused r.unused tie,l.lifted_stencil lib,r.lifted_stencil lib,
    correction,l.offset_nil,r.offset_nil,zero_dotProduct,dotProduct_zero,zero_add,zero_add]
  rfl

end Admitted

theorem InHand.under_s {D : Details} {B : h.Bag} (test : B.InHand false c₁ c₂ D)
    (lib : Valid h L) :
    B.table c₁ c₂ = h.readUnits D.1.1.2 ⬝ᵥ B.current *ᵥ h.readUnits D.1.2.2 +
      (D.2.2 + D.2.1) := by
  rw [test.left.live.formula test.right.live lib test.tie,
    test.left.units.value,test.right.units.value,test.raw,test.clipped]

end Bag
end GMP.Panels.FrozenChart
