import GMP.Repairs.Difference
import GMP.Repairs.Ordinary

/-!
# Comparing claims with the geometric invariant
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

variable {J K : h.Peak} {p : h.Loose}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}

namespace Bag

variable {h} (B : h.Bag)

variable {sel : ℕ} {issue : Short.Issue} {y₀ : Records.Shelf} {c₀ : ℕ}
  {α₀ : Four.Pattern}

variable {ban : Classes.Ban} {code : ℕ}

structure Attests (S : Plugs.Store) (rank : ℕ → ℕ) (accept : Row n m → Pattern → Prop)
    (guide : Short.Guide (B.view false).virtual) : Prop where
  ordinary : guide.ordinary = Scene.supplemental h
  decision : guide.justified = B.justified S rank accept
  tests : B.Screens S rank accept

theorem Tested.small {B : h.Bag} (on : B.Tested r) : Scene.supplemental h r :=
  (h.supplemental_iff (B.known on.1)).mpr ⟨on.2.1,on.2.2.1⟩

namespace Duplicate
variable {B} (bad : B.Duplicate S rank accept array r w r₃ sel slot)
include bad

theorem upper (msg : B.Inquiry false D₁ r w sel ban) : B.Upper r w :=
  B.upper_of msg.first msg.second msg.same bad.level bad.tested

theorem outstanding (keep : D₁.keep r₃ = true) (id : B.purpose r w sel = modeOf code) :
    Posts.outstanding (B.pending S rank accept) D₁ array (B.ticket r w r₃ code) := by
  obtain ⟨p,a,b,_,both⟩ := bad.pair
  refine ⟨r₃,rfl,keep,r,w,r₃,code,p,rfl,a,b,?_⟩
  rw [trialCut,← id]
  exact both

theorem leftLine (msg : B.Inquiry false D₁ r w sel ban)
    (clear : B.Clear r) (ne : B.purpose r w sel ≠ 1) : B.Line r r₃ :=
  ⟨msg.first,bad.level,clear,(bad.left ne).1⟩

theorem rightLine (msg : B.Inquiry false D₁ r w sel ban)
    (clear : B.Clear w) (ne : B.purpose r w sel ≠ 0) : B.Line w r₃ :=
  ⟨msg.second,msg.same.symm.trans bad.level,clear,(bad.right ne).1⟩

end Duplicate

namespace Attests
variable {B} {guide : Short.Guide (B.view false).virtual}
  (ver : B.Attests S rank accept guide)
include ver

theorem obstacle (tested : B.Tested r₃) (up : B.Upper r w) (lev : h.rank r = h.rank r₃+1)
    (line : code = 0 ∧ B.Line r r₃ ∨ code = 1 ∧ B.Line w r₃)
    (keep : D₁.keep r₃ = true)
    (pending : Posts.outstanding (B.pending S rank accept) D₁ array (B.ticket r w r₃ code)) :
    Short.Obstacle guide D₁ (Posts.outstanding (B.pending S rank accept) D₁ array) r w r₃ code := by
  refine ⟨keep,by rw [ver.ordinary]; exact tested.small,lev,pending,?_⟩
  intro vital
  rw [ver.decision]
  refine ⟨r,w,r₃,code,rfl,up,tested,?_⟩
  rcases line with ⟨rfl,col⟩|⟨rfl,col⟩ <;> exact ver.tests.one tested vital col

end Attests
end Bag
end GMP.Panels.FrozenChart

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

variable {J K : h.Peak} {p : h.Loose}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}

namespace Bag

variable {h} (B : h.Bag)

variable {sel : ℕ} {issue : Short.Issue} {y₀ : Records.Shelf} {c₀ : ℕ}
  {α₀ : Four.Pattern}

variable {ban : Classes.Ban} {code : ℕ}

namespace Attests
variable {B} {guide : Short.Guide (B.view false).virtual}
  (ver : B.Attests S rank accept guide)
include ver

theorem twin (msg : B.Inquiry false D₁ r w 2 ban)
    (step : (B.view false).virtual.Reach r w)
    (bad : B.Duplicate S rank accept array r w r₃ 2 slot)
    (id : B.purpose r w 2 = 2) (l : B.Clear r) (s : B.Clear w)
    (keep : D₁.keep r₃ = true)
    (lx : (B.view false).virtual.A r r₃ ≠ 0)
    (rx : (B.view false).virtual.A w r₃ ≠ 0) :
    Short.Twin guide D₁ (Posts.outstanding (B.pending S rank accept) D₁ array) r w r₃ := by
  refine ⟨by rw [ver.ordinary]; exact bad.tested.small,bad.outstanding keep id,?_⟩
  intro z req lz rz possible
  obtain ⟨_,on,lev,_⟩ := B.display lz
  have eq : h.rank z = h.rank r₃ := Nat.succ.inj (lev.symm.trans bad.level)
  have checked : B.Tested z := ⟨on,by rw [eq]; exact bad.tested.2.1,
    B.shared_plain step lz rz,by rw [eq]; exact bad.tested.2.2.2⟩
  rw [ver.decision]
  refine ⟨r,w,r₃,2,rfl,bad.upper msg,bad.tested,?_⟩
  change Four.Review _ _ (h.cutAt rank r w 2)
  rw [h.cut_pair]
  exact ver.tests.two bad.tested checked possible (bad.leftLine msg l (by omega))
    (bad.rightLine msg s (by omega)) lx rx lz rz

theorem hidden (msg : B.Inquiry false D₁ r w 4 (true,(D₁.tint r₁).val))
    (forced : B.forced r w) (nz : (B.view false).virtual.A w r₁ ≠ 0)
    (valid : Posts.Permitted D₁ (true,(D₁.tint r₁).val) r₃)
    (bad : B.Duplicate S rank accept array r w r₃ 4 slot) :
    Short.Hidden guide D₁ (Posts.outstanding (B.pending S rank accept) D₁ array) r w r₃ r₁ := by
  obtain ⟨_,on,lev,_⟩ := B.display nz
  have eq : h.rank r₁ = h.rank r₃ :=
    Nat.succ.inj (lev.symm.trans (msg.same.symm.trans bad.level))
  have checked : B.Tested r₁ := ⟨on,by rw [eq]; exact bad.tested.2.1,
    B.direct_plain (B.forced_latched forced) nz,by rw [eq]; exact bad.tested.2.2.2⟩
  refine ⟨valid.1,bad.level,by rw [ver.ordinary]; exact bad.tested.small,
    by rw [ver.ordinary]; exact checked.small,
    fun e => valid.2 rfl (congrArg Fin.val e.symm),bad.outstanding valid.1 rfl,?_⟩
  intro possible
  rw [ver.decision]
  refine ⟨r,w,r₃,4,rfl,bad.upper msg,bad.tested,?_⟩
  have ne : B.purpose r w 4 ≠ 1 := by change 0 ≠ 1; decide
  exact ver.tests.hidden bad.tested checked possible msg.first msg.second forced bad.level nz
    (bad.left ne).2 (bad.left ne).1

end Attests
end Bag
end GMP.Panels.FrozenChart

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

variable {J K : h.Peak} {p : h.Loose}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}

namespace Bag

variable {h} (B : h.Bag)

variable {sel : ℕ} {issue : Short.Issue} {y₀ : Records.Shelf} {c₀ : ℕ}
  {α₀ : Four.Pattern}

variable {ban : Classes.Ban} {code : ℕ}

namespace Duplicate

variable {B} (bad : B.Duplicate S rank accept array r w r₃ 2 slot)
  (msg : B.Inquiry false D₁ r w 2 ban)
  (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
  (day : Tour.Realizes G B.activeAt rot rank)

include bad msg lib stored day

theorem same_hit (id : B.purpose r w 2 = 2) (zero : (B.view false).virtual.A r r₃ = 0)
    (p : Pattern) (i j : Bool) :
    ((h.quad S true r₃).perm p).hit i (h.beam rank r) ↔
    ((h.quad S true r₃).perm p).hit j (h.beam rank r) := by
  obtain ⟨free,far⟩ := bad.left (by omega)
  have seen := B.touch_material lib stored day msg.first bad.tested.1 bad.level
    bad.tested.2.2.1 free far
  have tot := summed S rank (h.bundleAt S r w 0) bad.tested.2.2.2 p
  rw [bundleAt,Cords.bundle,Cords.split_columns,Cords.split_columns,Cords.split_columns] at tot
  simp only [zero_ne_one,ite_false,ite_true,Cords.padded,add_zero] at tot
  have eq := (show ∀ a b : Bit, a + b = 0 → a = b by decide) _ _ (tot.trans (seen.trans zero))
  have reads := (bad.upper msg).detects lib stored day bad.tested.1 bad.tested.2.2.2 p
  rw [← reads,← reads]
  cases i <;> cases j <;> first | rfl | rw [eq]

theorem choose (id : B.purpose r w 2 = 2) (zero : (B.view false).virtual.A r r₃ = 0)
    (keep : D₁.keep r₃ = true) :
    let code := if (B.response S rank r w r₃ slot).2.2.1 then 0 else 1
    Posts.outstanding (B.pending S rank accept) D₁ array (B.ticket r w r₃ code) := by
  obtain ⟨p,a,tbl,⟨j,rfl⟩,both⟩ := bad.pair
  rw [id,cut_pair] at both
  have reads := (bad.upper msg).detects lib stored day bad.tested.1 bad.tested.2.2.2 p j
  dsimp only [response]
  simp only [decide_eq_true_eq,reads]
  split
  next yes =>
    exact ⟨r₃,rfl,keep,r,w,r₃,0,p,rfl,a,tbl,fun i =>
      (bad.same_hit msg lib stored day id zero p j i).mp yes⟩
  next no =>
    refine ⟨r₃,rfl,keep,r,w,r₃,1,p,rfl,a,tbl,?_⟩
    change ((h.quad S true r₃).perm p).Both (h.beam rank w)
    intro i
    have miss := mt (bad.same_hit msg lib stored day id zero p i j).mp no
    exact (show ∀ a b c d : Bool, (a ^^ c) ≠ (b ^^ d) → ¬ a ≠ b → c ≠ d by decide)
      _ _ _ _ (both i) miss

end Duplicate
end Bag
end GMP.Panels.FrozenChart
