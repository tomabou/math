import GMP.Crossings.Limb

/-!
# Numeric and Boolean tests of a chosen column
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

noncomputable def combination (r w : Row n m) (sel : ℕ) :=
  let a := h.stencil (h.upperPort (h.token r))
  let b := h.stencil (h.upperPort (h.token w))
  if sel = 0 then a else if sel = 1 then b else a+b

def bundleAt (S : Plugs.Store) (r w : Row n m) (sel : ℕ) :=
  Cords.bundle (n,sel,Bag.body h S false r,Bag.body h S false w)

noncomputable def cutAt (rank : ℕ → ℕ) (r w : Row n m) (sel : ℕ) :=
  voice rank (h.combination r w sel)

theorem cut_left (rank : ℕ → ℕ) (r w : Row n m) :
    h.cutAt rank r w 0 = h.beam rank r := rfl

theorem cut_right (rank : ℕ → ℕ) (r w : Row n m) :
    h.cutAt rank r w 1 = h.beam rank w := rfl

theorem cut_pair (rank : ℕ → ℕ) (r w : Row n m) :
    h.cutAt rank r w 2 = Four.Scene.add (h.beam rank r) (h.beam rank w) :=
  voice_add _ _ _

namespace Bag

variable {h} (B : h.Bag) {i' j' : ℕ}

theorem limb_upper (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (day : Tour.Realizes G B.activeAt rot rank)
    (on : B.sense false r) (pos : 0 < h.rank r) (even : h.rank r % 2 = 0)
    (left : B.OffTree i') (right : B.OffTree j') :
    Cords.touch rank (Records.limb n i' j') (body h S false r) =
      Refresh.wave rank (h.stencil (h.upperPort (h.token r))) i' +
      Refresh.wave rank (h.stencil (h.upperPort (h.token r))) j' := by
  have side := h.list_side S false r
  rw [decide_eq_true even] at side
  exact B.limb_value day left right (B.admit_list lib stored on false (fun _ => pos)) side

theorem limb_bundle (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (day : Tour.Realizes G B.activeAt rot rank)
    (l : B.sense false r) (s : B.sense false w) (eq : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (even : h.rank r % 2 = 0)
    (left : B.OffTree i') (right : B.OffTree j') (sel : ℕ) :
    Cords.both rank (Records.limb n i' j') (h.bundleAt S r w sel) =
      Refresh.wave rank (h.combination r w sel) i' + Refresh.wave rank (h.combination r w sel) j' := by
  have a := B.limb_upper lib stored day l pos even left right
  have b := B.limb_upper lib stored day s (pos.trans_eq eq) (eq ▸ even) left right
  rw [bundleAt,Cords.bundle,Cords.split_columns]
  dsimp only [combination]
  by_cases z : sel = 0
  · simp only [z,zero_ne_one,ite_false,ite_true,Cords.padded,add_zero,a]
  by_cases o : sel = 1
  · simp only [o,one_ne_zero,ite_false,ite_true,Cords.padded,zero_add,b]
  simp only [ite_eq_right o,ite_eq_right z,a,b,wave_add,Pi.add_apply]
  exact add_add_add_comm _ _ _ _

end Bag
end GMP.Panels.FrozenChart

/-!
# Reading the two paths of a comparison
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

variable {i' j' : ℕ} {q₀ : Four.Quad ℕ}

variable {sel : ℕ}

structure Upper (r w : Row n m) : Prop where
  first : B.sense false r
  second : B.sense false w
  same : h.rank r = h.rank w
  pos : 0 < h.rank r
  even : h.rank r % 2 = 0

namespace Upper

variable {B} (call : B.Upper r w)
  (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
  (day : Tour.Realizes G B.activeAt rot rank)

include call lib stored day

theorem path (left : B.OffTree i') (right : B.OffTree j') (sel : ℕ) :
    Cords.both rank (Records.limb n i' j') (h.bundleAt S r w sel) ≠ 0 ↔
      Four.Path (h.cutAt rank r w sel) i' j' := by
  rw [B.limb_bundle lib stored day call.first call.second call.same call.pos call.even left right]
  exact (show ∀ a b : Bit, a+b ≠ 0 ↔ decide (a ≠ 0) ≠ decide (b ≠ 0) by decide) _ _

theorem reading (on : B.sense false r₃) (odd : h.rank r₃ % 2 ≠ 0) (p : Pattern) (b : Bool)
    (sel : ℕ) :
    Cords.both rank (h.copyAt S r₃ p b).2.2 (h.bundleAt S r w sel) ≠ 0 ↔
      ((h.quad S true r₃).perm p).hit b (h.cutAt rank r w sel) := by
  have q := B.row_quad lib stored on true (by simp) odd
  let x := (h.quad S true r₃).perm p
  have a : B.OffTree (x.start b) := q.off (by rw [← Four.Quad.perm_region _ p]; exact x.start_in b)
  have d : B.OffTree (x.stop b) := q.off (by rw [← Four.Quad.perm_region _ p]; exact x.stop_in b)
  dsimp only [copyAt]
  rw [ite_eq_right odd]
  exact call.path lib stored day a d sel

theorem detects (on : B.sense false r₃) (odd : h.rank r₃ % 2 ≠ 0) (p : Pattern) (b : Bool) :
    Cords.touch rank (h.copyAt S r₃ p b).2.2 (body h S false r) ≠ 0 ↔
      ((h.quad S true r₃).perm p).hit b (h.beam rank r) := by
  have eq := call.reading lib stored day on odd p b 0
  rw [cut_left,bundleAt,Cords.bundle,Cords.split_columns] at eq
  simpa only [zero_ne_one,ite_false,ite_true,Cords.padded,add_zero] using eq

theorem repair_flag (on : B.sense false r₃) (odd : h.rank r₃ % 2 ≠ 0) (sel : ℕ) :
    let q := h.quad S true r₃
    Cords.both rank (Records.limb n q.a q.c) (h.bundleAt S r w sel) ≠ 0 ↔
      Four.Path (h.cutAt rank r w sel) q.a q.c := by
  have q := B.row_quad lib stored on true (by simp) odd
  exact call.path lib stored day (q.off (.inl rfl)) (q.off (.inr (.inr (.inl rfl)))) sel

end Upper
end Bag
end GMP.Panels.FrozenChart
