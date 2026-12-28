import GMP.Bands.Level

/-!
# A low private row and a confined upper column

The class number is the shell identifier. The rectangle number
already fixes the step, so there is no composite key comparison.
-/

namespace GMP.Bands

open GMP.Panels GMP.Contact GMP.Near.Fixed

def test (i j : ℕ) : Bit := if i+1 = j then 1 else 0

def key (v : Mark) := if v.2.2 then v.1+1 else 0

theorem zero (i : ℕ) : test i 0 = 0 := ite_eq_right (Nat.succ_ne_zero i)

theorem link_key (v w : Mark)
    (right : w.2.2 = true → v.1 = w.1 → v.2.1 = w.2.1+1) :
    Contact.link v w = test v.1 (key w) := by
  by_cases b : w.2.2 = true
  · by_cases c : v.1 = w.1
    · simp [Contact.link,key,test,b,c,right b c]
    simp [Contact.link,key,test,b,c]
  simp [Contact.link,key,test,b]

theorem link_row (v w : Mark) (agree : w.1 = v.1 →
    w.2.2 = true ∧ v.2.1 = w.2.1+1) :
    Contact.link v w = test w.1 (v.1+1) := by
  by_cases c : w.1 = v.1
  · obtain ⟨a,b⟩ := agree c
    simp [Contact.link,test,c,a,b]
  simp [Contact.link,test,c,Ne.symm c]

end GMP.Bands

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

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

namespace Bag

variable {h} (B : h.Bag)

theorem corner (l : B.sense ε r) (s : B.sense ε w) (level : h.rank r = h.rank w + 1) :
    (B.view ε).virtual.A r w = B.table (h.upperPort (h.token r)) (h.lowerPort (h.token w)) :=
  ite_eq_left ⟨l,s,level⟩

theorem private_row (l : B.sense ε r) (s : B.sense ε w) (level : h.rank r = h.rank w+1)
    (yes : h.suspended w = true) :
    (B.view ε).virtual.A r w = Bands.test (h.crest w) (Bands.key (h.upTag r)) := by
  have cap := h.rank_bound r
  obtain ⟨J,up⟩ := h.hung_at (B.known s) yes
  obtain ⟨j,gap,eq⟩ := B.at_high s (by omega) up
  have near : B.table (h.lowerPort (h.token w)) (h.upperPort (h.token r)) =
      h.plate (h.lowerPort (h.token w)) (h.upperPort (h.token r)) := by
    rw [eq,B.private_contact gap]
  rw [B.corner l s level,B.reduced.symmetric,near,
    (h.lo_mark (B.known s)).private_entry (h.up_mark (B.known l) (by omega)) yes]
  refine (Bands.link_key _ _ ?_)
  intro a b
  obtain ⟨u,_,_,f,_,sz⟩ := h.high_labels up
  have own : h.crest w = h.topID J := congrArg Prod.fst sz
  have v := (h.high_crest (J := J) (B.known l) level).mpr ⟨Eq.trans b.symm own,a⟩
  obtain ⟨e,_,_,g,ty,_⟩ := h.high_labels v
  rw [sz,ty]
  have := up.2.1
  dsimp only
  omega

theorem latched_row (l : B.sense ε r) (s : B.sense ε w) (level : h.rank r = h.rank w+1)
    (lock : B.Latched r) (plain : h.suspended w = false) :
    (B.view ε).virtual.A r w = Bands.test (h.crest w) (h.crest r+1) := by
  obtain ⟨J,b,lo,a,eq⟩ := B.latched_link level lock
  rw [B.corner l s level,eq,(h.up_mark (B.known l) (by omega)).private_entry (h.lo_mark (B.known s)) a]
  refine Bands.link_row _ _ ?_
  intro same
  obtain ⟨e,_,_,gr,label,_⟩ := h.low_labels lo
  have own : h.crest w = h.topID J := Eq.trans same (congrArg Prod.fst label)
  obtain ⟨pos,dir⟩ := h.ordinary_at (B.known s) plain own
  have v : h.Low J (h.rank w-1) w :=
    ⟨(h.crest_iff (B.known s)).mp own,by omega,dir⟩
  obtain ⟨y,_,_,grade,_,sz⟩ := h.low_labels v
  rw [label,sz]
  exact ⟨rfl,by dsimp only; omega⟩

end Bag
end GMP.Panels.FrozenChart

/-!
# Two ordinary positions cannot meet an omitted same-shell term

For a high exit and a low exit of a common shell, the demand
condition forces the companion column. All eligible low exits
have the color which the controller excludes.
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

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

def Apart (r w : Row n m) :=
  h.crest r = 0 ∨ h.crest w ≠ h.crest r

namespace Bag

variable {h} (B : h.Bag)

def Clear (r : Row n m) :=
  ∀ J d, h.High J d r → d ≤ B.height J

theorem shield (s : B.sense ε w)
    (plain : h.suspended w = false) (mouth : h.Mouth J w) :
    B.height J < h.rank w ∧ h.Low J (h.rank w-1) w := by
  have tag := (h.crest_iff (B.known s)).mpr mouth
  obtain ⟨pos,b⟩ := h.ordinary_at (B.known s) plain tag
  have low : h.Low J (h.rank w-1) w := ⟨mouth,by omega,b⟩
  have := B.at_low s low
  exact ⟨by omega,low⟩

theorem separate (l : B.sense ε r) (s : B.sense ε w) (level : h.rank r = h.rank w+1)
    (plain : h.suspended w = false) (open₀ : ¬B.Latched r)
    (clear : B.Clear r) : h.Apart r w := by
  by_cases nil : h.crest r = 0
  · exact .inl nil
  right
  intro eq
  obtain ⟨J,mouth,label⟩ := h.mouth_of_crest (B.known l) (Nat.pos_of_ne_zero nil)
  have u := (h.crest_iff (B.known s)).mp (eq.trans label)
  have gap := (B.shield s plain u).1
  by_cases b : Scene.descends h r
  · exact open₀ ⟨J,h.rank w,gap,mouth,level,b⟩
  exact gap.not_ge (clear J _ ⟨mouth,level,b⟩)

theorem protected_column (reach : B.Mated r w) (free : ¬B.forced r w) : B.Clear r :=
  fun J d high => le_of_not_gt fun before =>
    free ⟨J,d,before,high,(reach J d before).1 high⟩

theorem low_companion (level : h.rank r = d+1)
    (latched : B.Latched r) : B.Clear r := by
  obtain ⟨_,_,lo⟩ := B.latched_of level latched
  exact fun _ _ hi => (hi.2.2 lo.2.2).elim

theorem upper_is_open (v : B.forced r w) : ¬B.Latched r := by
  obtain ⟨_,_,_,hi,_⟩ := v
  rintro ⟨_,_,_,lo⟩
  exact hi.2.2 lo.2.2

theorem locked_support (gap : B.height J < d) (lo : h.Low J d r)
    (nz : (B.view ε).virtual.A r w ≠ 0) : h.Low J (d-1) w := by
  obtain ⟨_,_,lev,hit⟩ := B.display nz
  obtain ⟨e,read,id,v,_⟩ := lo.facts
  have eq := lo.2.1
  have old : B.count (.inl J)+1 < e.step := by unfold height at gap; omega
  rw [Scene.top_inlet (e := h.token r) read lo.2.2,id,B.private_contact old] at hit
  exact h.low_of_contact (e := h.token w) (i := d-1) (by change h.rank w = _; omega)
    (by omega : 1 < e.step) hit

theorem one_color (decr : (B.view ε).initial.Refines D₁) (lock : B.Latched r) :
    ∃ j, D₁.On ((B.view ε).virtual.A r) j := by
  obtain ⟨J,d,gap,lo⟩ := lock
  by_cases active : ∃ w, (B.view ε).virtual.A r w ≠ 0
  · obtain ⟨a₁,p⟩ := active
    refine ⟨D₁.tint a₁,fun i _ nz => decr.same _ _ ?_⟩
    exact h.low_tint (B.locked_support gap lo nz) (B.locked_support gap lo p)
  exact ⟨r,fun i _ nz => (active ⟨i,nz⟩).elim⟩

end Bag
end GMP.Panels.FrozenChart

/-!
# The exact exclusions used for a query

For the forced call the excluded color comes from an actual
hit of the companion column. Its identity need not be known
when the dynamic index is built.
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

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

namespace Bag

variable {h} (B : h.Bag)

def Safe (r w : Row n m) :=
  h.suspended w = false → ¬B.Latched r → h.Apart r w

theorem closed_safe (l : B.sense ε r) (s : B.sense ε w) (level : h.rank r = h.rank w+1)
    (clear : B.Clear r) : B.Safe r w :=
  fun b a => B.separate l s level b a clear

theorem forced_safe (l : B.sense ε r) (s : B.sense ε w) (level : h.rank r = h.rank w+1)
    (decr : (B.view ε).initial.Refines D₁) (force : B.forced r r₂)
    (hit : (B.view ε).virtual.A r₂ r₃ ≠ 0)
    (outside : D₁.tint w ≠ D₁.tint r₃) : B.Safe r w := by
  obtain ⟨J,i,gap,hi,lo⟩ := force
  intro plain _
  right
  intro eq
  have own := (h.crest_iff (B.known l)).mpr hi.1
  have m := (h.crest_iff (B.known s)).mp (eq.trans own)
  have grade := Nat.succ.inj (level.symm.trans hi.2.1)
  rw [← grade] at gap hi lo
  exact outside (decr.same w r₃
    (h.low_tint (B.shield s plain m).2 (B.locked_support gap lo hit)))

theorem earlier (l : B.sense false r) (level : h.rank r = d+1) :
    Contact.late (h.upTag r) = true ↔ B.Latched r := by
  constructor
  · intro p
    obtain ⟨J,j,_,gt,_,la⟩ := (h.up_mark (B.known l) (by omega)).postponed p
    have nm : h.crest r = h.topID J := congrArg Prod.fst la
    have dir : Scene.descends h r := by
      apply (h.turn_iff _).mp
      have q : (!turn (h.word r) r.val) = false := congrArg (fun v => v.2.2) la
      simpa using q
    have low : h.Low J d r := ⟨(h.crest_iff (B.known l)).mp nm,level,dir⟩
    obtain ⟨u,read,id,grade,labels,_⟩ := h.low_labels low
    have he : u.step = j := congrArg (fun v => v.2.1) (labels.symm.trans la)
    have used := (B.at_draft read).mp l
    have count : B.count (.inl J) = 0 :=
      Nat.eq_zero_of_not_pos (fun pos => (used.2 J id).1 ⟨pos,.inl rfl⟩)
    exact ⟨J,d,by unfold height; omega,low⟩
  exact fun locked => (B.latched_link level locked).choose_spec.2.2.1

end Bag
end GMP.Panels.FrozenChart
