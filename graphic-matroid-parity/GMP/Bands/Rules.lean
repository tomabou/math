import GMP.Bands.Support

/-!
# Classifying two columns with scalar fields

For a shell the only dynamic input is the number of steps
already used. Under S this is zero for every open shell.
-/

namespace GMP.Bands

open GMP.Cost GMP.Panels GMP.Near.Fixed GMP.Contact

abbrev Slip := ℕ × Bool × Bool

def slip (z : Mark × ℕ) : Slip :=
  (z.1.1,z.1.2.2,!z.1.2.2 && decide (z.2 + 1 < z.1.2.1))

def forces (z : Slip × Slip) :=
  z.2.2.2 && decide (z.1.1 = z.2.1) && z.1.2.1

def routing (z : Slip × Slip) :=
  classify (forces z,forces (z.2,z.1))

def slipCode : Formula Bit slip := by fixed_formula

def routingCode : Formula Bit routing := by fixed_formula [classifyCode]

end GMP.Bands

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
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

open GMP.Queries
open GMP.Queries.Posts (Permitted CorrectAt Reads BasicSearch FullSearch)
open Dispatch (lookup keys exclude)

variable {ban : Classes.Ban} {sel : ℕ} {U Y : Type} {proc : Posts.System U Y}
  {π : Posts.Plan proc (numRows n m)} {time : Posts.Date π} {driver : Posts.Control proc}

open GMP.Bands (Slip)

noncomputable def slipAt (r : Row n m) : Slip :=
  (h.crest r,(h.upTag r).2.2,decide (B.Latched r))

def Descent (r : Row n m) (i : ℕ) : Prop :=
  ∀ J, h.Mouth J r → B.count (.inl J) = i

theorem descends_s (l : B.sense false r) : B.Descent r 0 := by
  rintro J ⟨e,z,t⟩
  have a := (B.at_draft z).mp l
  exact Nat.eq_zero_of_not_pos fun pos => (a.2 J t).1 ⟨pos,.inl rfl⟩

theorem slipAt_upper (l : B.sense ε r) (pos : 0 < h.rank r) (pay : B.Descent r i) :
    Bands.slip (h.upTag r,i) = B.slipAt r := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (!(h.upTag r).2.2 && decide (i+1 < (h.upTag r).2.1)) = decide (B.Latched r)
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨intro₀,step⟩
    have late : Contact.late (h.upTag r) = true := by
      simp [Contact.late,intro₀,show 1 < (h.upTag r).2.1 by omega]
    obtain ⟨J,j,_,_,_,la⟩ := (h.up_mark (B.known l) pos).postponed late
    have name : h.crest r = h.topID J := congrArg Prod.fst la
    have mouth := (h.crest_iff (B.known l)).mp name
    have dir : Scene.descends h r := by
      apply (h.turn_iff _).mp
      change (!turn (h.word r) r.val) = false at intro₀
      simpa using intro₀
    have low : h.Low J (h.rank r-1) r := ⟨mouth,by omega,dir⟩
    obtain ⟨e,_,_,eq,atTop,_⟩ := h.low_labels low
    rw [atTop] at step
    dsimp only at step
    refine ⟨J,_,?_,low⟩
    rw [height,pay J mouth]
    omega
  rintro ⟨J,d,gap,lo⟩
  obtain ⟨e,_,_,eq,atTop,_⟩ := h.low_labels lo
  rw [atTop]
  rw [height,pay _ lo.1] at gap
  exact ⟨rfl,by dsimp only; omega⟩

theorem force_bit (l : B.sense ε r) (s : B.sense ε w) (same : h.rank r = h.rank w) :
    Bands.forces (B.slipAt r,B.slipAt w) = decide (B.forced r w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bands.forces,slipAt,Bool.and_eq_true,decide_eq_true_eq,B.forced_iff l s same,
    and_assoc]
  exact and_congr_right fun _ => and_congr_left' ⟨of_decide_eq_true,decide_eq_true⟩

theorem dispatch_bit (l : B.sense ε r) (s : B.sense ε w) (same : h.rank r = h.rank w) :
    Bands.routing (B.slipAt r,B.slipAt w) = B.verdict r w := by
  simp only [Bands.routing,B.force_bit l s same,B.force_bit s l same.symm,verdict]

end Bag
end GMP.Panels.FrozenChart

/-!
# Fixed channel requests

Every row is registered in exactly one block at each level.
Both blocks have step channels, and only the ordinary block
also uses the physical query. A zero key cancels its slot.
-/

namespace GMP.Bands

open GMP.Cost GMP.Panels GMP.Near.Fixed GMP.Contact

abbrev OptionAt := ℕ × Bool × Slip × Slip
abbrev Filter := Bool × ℕ × ℕ

def lane (z : OptionAt) : Bool :=
  z.2.1 || (if z.1 = 0 then z.2.2.1.2.2 else if z.1 = 1 then z.2.2.2.2.2 else false)

def ceilingAt (z : Bool × Slip) :=
  if z.1 && !z.2.2.1 then 0 else z.2.1+1

def pass (z : OptionAt) : Filter :=
  (lane z,if z.1 = 1 then 0 else ceilingAt (z.2.1,z.2.2.1),
    if z.1 = 0 then 0 else ceilingAt (z.2.1,z.2.2.2))

def passCode : Formula Bit pass := by fixed_formula

def score (i : ℕ) (f : Filter) := test i f.2.1 + test i f.2.2

variable {l r : Slip} {j i : ℕ} {b : Bool}

theorem ceiling_bound {L : ℕ} (v : Slip) (h : v.1 < L) (b : Bool) :
    ceilingAt (b,v) ≤ L := by
  unfold ceilingAt
  dsimp only
  split <;> omega

theorem pass_bound {L : ℕ} (left : l.1 < L) (right : r.1 < L) :
    (pass (j,b,l,r)).2.1 ≤ L ∧ (pass (j,b,l,r)).2.2 ≤ L := by
  have a := ceiling_bound l left b
  have c := ceiling_bound r right b
  simp only [pass]
  constructor <;> split <;> omega

theorem first (i : ℕ) (b : Bool) (l r : Slip) :
    score i (pass (0,b,l,r)) = test i (ceilingAt (b,l)) := by
  simp [score,pass,zero]

theorem second (i : ℕ) (b : Bool) (l r : Slip) :
    score i (pass (1,b,l,r)) = test i (ceilingAt (b,r)) := by
  simp [score,pass,zero]

theorem both (i : ℕ) (b : Bool) (l r : Slip) :
    score i (pass (2,b,l,r)) = test i (ceilingAt (b,l)) + test i (ceilingAt (b,r)) := rfl

end GMP.Bands

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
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

open GMP.Queries
open GMP.Queries.Posts (Permitted CorrectAt Reads BasicSearch FullSearch)
open Dispatch (lookup keys exclude)

variable {ban : Classes.Ban} {sel : ℕ} {U Y : Type} {proc : Posts.System U Y}
  {π : Posts.Plan proc (numRows n m)} {time : Posts.Date π} {driver : Posts.Control proc}

noncomputable def channel (r w : Row n m) (sel : ℕ) (b : Bool) : Bands.OptionAt :=
  (B.purpose r w sel,b,B.slipAt r,B.slipAt w)

noncomputable def filterAt (r w : Row n m) (sel : ℕ) (b : Bool) : Bands.Filter :=
  Bands.pass (B.channel r w sel b)

theorem single_latched (q : B.Latched r ∨ B.Latched w) (small : sel ≤ 4) :
    B.purpose r w sel ≤ 1 := by
  by_cases middle : sel = 2
  · rw [purpose,middle]
    simp [Bands.select,q]
  unfold purpose Bands.select
  dsimp only
  split_ifs <;> omega

theorem private_value (l : B.sense ε r) (s : B.sense ε w) (lvl : h.rank r = h.rank w+1)
    (condition : h.suspended w = true ∨ B.Latched r) :
    (B.view ε).virtual.A r w =
      Bands.test (h.crest w) (Bands.ceilingAt (h.suspended w,B.slipAt r)) := by
  cases p : h.suspended w
  · exact B.latched_row l s lvl (condition.resolve_left (by simp [p])) p
  rw [B.private_row l s lvl p]
  simp only [Bands.key,Bands.ceilingAt,slipAt,upTag,Bool.true_and]
  by_cases hi : turn (h.word r) r.val = true
  · simp [hi]
  simp [Bool.eq_false_iff.mpr hi]

end Bag
end GMP.Panels.FrozenChart

/-!
# Exact responses in the step channels
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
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

open GMP.Queries
open GMP.Queries.Posts (Permitted CorrectAt Reads BasicSearch FullSearch)
open Dispatch (lookup keys exclude)

variable {ban : Classes.Ban} {sel : ℕ} {U Y : Type} {proc : Posts.System U Y}
  {π : Posts.Plan proc (numRows n m)} {time : Posts.Date π} {driver : Posts.Control proc}

namespace Inquiry

variable {B} (msg : B.Inquiry ε D₁ r w sel ban)

include msg

theorem purpose_le : B.purpose r w sel ≤ 2 := Bands.chosen _ msg.small _ _

theorem double_free (all : B.purpose r w sel = 2) : ¬B.Latched r ∧ ¬B.Latched w :=
  not_or.mp (fun q => (B.single_latched (sel := sel) q msg.small).not_gt (by omega))

theorem private_hit (valid : Posts.Permitted D₁ ban r₃)
    (lev : h.rank r = h.rank r₃ + 1) (side : h.suspended r₃ = b)
    (fee : (B.filterAt r w sel b).1 = true) :
    (lookup (B.view ε).virtual D₁ r w).column (B.purpose r w sel) r₃ =
      Bands.score (h.crest r₃) (B.filterAt r w sel b) := by
  subst b
  have low := B.kept_at msg.refines valid.1
  have grade := msg.same.symm.trans lev
  rw [filterAt,channel,Dispatch.Lookup.column]
  change Bands.lane (B.purpose r w sel,h.suspended r₃,B.slipAt r,B.slipAt w) = true at fee
  rcases msg.purpose_le.eq_or_lt with two|small
  · have plain : h.suspended r₃ = true := by simpa [two,Bands.lane] using fee
    rw [two,Bands.both]
    exact congrArg₂ (· + ·) (B.private_value msg.first low lev (.inl plain))
      (B.private_value msg.second low grade (.inl plain))
  by_cases a : B.purpose r w sel = 0
  · rw [a,Bands.first]
    exact B.private_value msg.first low lev (by simpa [a,Bands.lane,slipAt] using fee)
  have one : B.purpose r w sel = 1 := by omega
  rw [one,Bands.second]
  exact B.private_value msg.second low grade (by simpa [one,Bands.lane,slipAt] using fee)

theorem passage (valid : Posts.Permitted D₁ ban r₃)
    (lev : h.rank r = h.rank r₃ + 1) (side : h.suspended r₃ = b)
    (off : (B.filterAt r w sel b).1 = false) :
    h.suspended r₃ = false ∧
      (B.purpose r w sel ≠ 1 → ¬B.Latched r ∧ h.Apart r r₃) ∧
      (B.purpose r w sel ≠ 0 → ¬B.Latched w ∧ h.Apart w r₃) := by
  subst b
  change Bands.lane (B.purpose r w sel,h.suspended r₃,B.slipAt r,B.slipAt w) = false at off
  have plain : h.suspended r₃ = false := by
    cases e : h.suspended r₃
    · rfl
    simp [Bands.lane,e] at off
  have z := msg.purpose_le
  refine ⟨plain,fun l => ?_,fun a => ?_⟩
  · have f : ¬B.Latched r := by
      by_cases both : B.purpose r w sel = 2
      · exact (msg.double_free both).1
      have zero : B.purpose r w sel = 0 := by omega
      simpa [Bands.lane,zero,plain,slipAt] using off
    exact ⟨f,msg.left l _ valid lev plain f⟩
  have f : ¬B.Latched w := by
    by_cases both : B.purpose r w sel = 2
    · exact (msg.double_free both).2
    have one : B.purpose r w sel = 1 := by omega
    simpa [Bands.lane,one,plain,slipAt] using off
  exact ⟨f,msg.right a _ valid (msg.same.symm.trans lev) plain f⟩

theorem budget (b : Bool) :
    (B.filterAt r w sel b).2.1 ≤ numRows n m ∧ (B.filterAt r w sel b).2.2 ≤ numRows n m :=
  Bands.pass_bound (l := B.slipAt r) (r := B.slipAt w) (j := B.purpose r w sel) (b := b)
    (h.crest_limit (B.known msg.first)) (h.crest_limit (B.known msg.second))

end Inquiry

end Bag
end GMP.Panels.FrozenChart
