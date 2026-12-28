import GMP.Time.Search.Apply

/-!
# Logical description of a batch of unions

One seed and the old names on the roll suffice to describe the new
block, including the old common block on reuse. Only the seed can
need a new predecessor in the table of block names.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

def seed (d : Plan) : Run ℕ :=
  branch (Cost.eq d.bud 0)
    (fun _ => branch (ret d.lower) (fun _ => ret d.y) (fun _ => ret d.joint))
    (fun _ => ret d.bud)

theorem seed_checked : Expr Bit seed := by certify_cost

theorem seed_cost (d : Plan) : (seed d).2 ≤ 3 := by
  by_cases h : d.bud = 0 <;> cases e : d.lower <;> simp [seed,branch,Cost.eq,ret,h,e]

open scoped Classical

variable {n m k : ℕ} {x y g z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {c : Config (Node n m)} {f : Fork (Node n m)}

structure Lump (t w : State (Node n m) Bit) (d : Plan) (xs : List (Node n m))
    (b : Node n m) : Prop where
  target : (seed d).1 = num b
  fixed : t.block b = b
  extra : b ∉ xs
  block : ∀ z, w.block z =
    if t.block z = b ∨ t.block z ∈ xs then b else t.block z
  pred : ∀ z, num (up w z) =
    if w.block z = b ∧ d.anchor ≠ 0 then d.anchor else num (t.parent (w.block z))

theorem virgin_name (core : c.Core t) (names : Config.BudNames t)
    (hk : t.known b = false) (hl : t.labeled b = false) (z : Node n m) :
    t.block z = b ↔ z = b := by
  have same := names.waiting _ hl
  exact ⟨fun e => core.single _ hk _ (e.trans same.symm), fun e => e.symm ▸ same⟩

theorem reserve_name (core : c.Core t) (names : Config.BudNames t) (a : c.Space t)
    (q : Bool) (z : Node n m) :
    t.block z = c.reserve t.used q ↔ z = c.reserve t.used q :=
  virgin_name core names (a.free _) (a.spare _) _

theorem Lump.names (a : Lump t w d xs b) (old : Config.BudNames t)
    (r : Roll.Roster c t w xs live) :
    ∀ z ∈ b :: xs, t.block z = z := by
  intro z mem
  rcases List.mem_cons.mp mem with rfl|hz
  · exact a.fixed
  exact old.waiting _ ((r.exactNew _).mp hz).2

theorem Lump.names_once (a : Lump t w d xs b) (r : Roll.Roster c t w xs live) :
    (b :: xs).Nodup := List.nodup_cons.mpr ⟨a.extra,r.once⟩

theorem Lump.prior (a : Lump t w d xs b) (ord : c.BlockOrder t) (z : Node n m) :
    t.block (w.block z) = w.block z := by
  rw [a.block]; split
  · exact a.fixed
  exact ord.fixed z

theorem Lump.into (a : Lump t w d xs b) (z : Node n m) :
    w.block z = b ↔ t.block z = b ∨ t.block z ∈ xs := by
  rw [a.block]
  split <;> tauto

theorem Lump.absorbs (a : Lump t w d xs b) (old : Config.BudNames t)
    (r : Roll.Roster c t w xs live) (hz : z ∈ xs) : w.block z = b := by
  rw [a.into,a.names old r _ (List.mem_cons_of_mem _ hz)]
  exact .inr hz

theorem Lump.whole (a : Lump t w d xs b) (eq : t.block x = t.block y) :
    w.block x = w.block y := by rw [a.block,a.block y,eq]

end GMP.Search.Change
