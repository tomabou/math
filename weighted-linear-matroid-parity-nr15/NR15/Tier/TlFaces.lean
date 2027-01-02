import NR15.Tier.TlPush
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical
variable {F : Type} [Field F] {i j k n m h q l p t r a b : ℕ}
    {u v w : Pile F} {z : Agenda F} {count date : ℕ → ℕ}
    {sp : Spine F}
variable {c y : Store F} {s s' : Sheet} {f : Piece F} {x : Library F}
variable {α β : Bool × Pile F} {A : Data F} {B : MapData F}
  [DecidableEq F]
open NR53.Phys.Uncut NR15.Small.Screen
variable {g g' : Cabinet F} {r₁ r₂ : Grid F} {op : Command F}
  {p p' : Packet F}
  {L L' : Mem (Pile F)} {α₀ β₀ : Marked F}

def settled (n : ℕ) (g : Cabinet F) := ∀ i, n ≤ i → (g.2 i).1 = 0

structure Faces (L L' : Mem (Pile F)) : Prop where
  same : ∀ i, ShortCopy (L i) (L' i)
  depth : ∀ i, 0 < (L' i).1 → 0 < (L' i).2.1

def showAll (x : Library F) :=
  tab (blankPile F) (extent x) (fun i => header (shelf x) (stack x i))

theorem Good.faces (e : Good n a x g.2) (v : ∀ i, TrueDepth (g.2 i))
    (f : ∀ i, n ≤ i → g.2 i = blankPile F) :
    Faces (showAll x) (thin g).2 := by
  refine ⟨?_,fun i p => Nat.pos_of_ne_zero (mt (v i).head.mpr p.ne')⟩
  intro i
  rw [showAll,e.size]
  by_cases b : i < n
  · rw [tab_in _ _ b]
    exact (e.valid _ b).thin.header
  change ShortCopy _ (thinPile (g.2 i))
  rw [tab_out _ _ (le_of_not_gt b),f _ (le_of_not_gt b)]
  exact ⟨rfl,rfl,fun _ => rfl⟩

theorem Faces.scan (e : Faces L L') (p : Packet F) (r : Grid F) :
    NR15.Small.Screen.read ((p,L),r) = NR15.Small.Screen.read ((p,L'),r) := by
  have m : (fun i => limitOf p.1.2.2.1 (L i)) =
      (fun i => limitOf p.1.2.2.1 (L' i)) := by
    funext i
    rw [limitOf,limitOf,(e.same _).len]
  simp only [NR15.Small.Screen.read,plug,Front.armed,m]
  rfl

theorem Faces.offset (e : Faces L L') (p : Packet F) (c : Command F) (b : Bool) :
    offsets (p,L) c b = offsets (p,L') c b := by
  have d : weight (p,L) c b = weight (p,L') c b := by
    funext i
    have h := e.same i
    simp only [weight,releasedCoeff,h.len]
    split_ifs <;> try rfl
    have u : 0 < (L' i).1 := by grind
    exact congrArg (fun z : Cell F => z.2.2.1) (h.top (e.depth i u))
  unfold offsets
  rw [d]

theorem Faces.step (e : Faces L L') (p : Packet F) (c : Command F) (r : Grid F) :
    advance (p,L) c r = advance (p,L') c r := by
  simp only [advance,refresh,e.offset]

theorem Faces.trial (e : Faces L L') (p : Packet F) (c : Command F) (r : Grid F) (q : ℕ) :
    sample (p,L) c q r = sample (p,L') c q r := by
  simp only [sample,rowMove,e.offset]

end NR15.Chamber.Vault

