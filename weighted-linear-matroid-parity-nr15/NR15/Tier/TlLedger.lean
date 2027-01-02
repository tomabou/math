import NR15.Tier.TlRound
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

def renewed (x : Library F) (L : Mem (Pile F)) :=
  next x (fun _ => 0) (fun i => fresh (stack x i) (L i))

theorem round_pop (p : Packet F) (L : Mem (Pile F)) (op : Command F)
    (e : i < p.1.1.1.1.1) :
    (NR15.Small.Screen.round (p,L) op).2 i = afterPop (flags p L op i) :=
  tab_in _ (popAt (flags p L op)) e

theorem Good.renewed (e : Good n a x g.2) (v : ∀ i, TrueDepth (g.2 i))
    (f : ∀ i, n ≤ i → g.2 i = blankPile F)
    (t : cols g = n) :
    Good n a (renewed x
      (NR15.Small.Screen.round ((thin g).1,showAll x) (nextCmd g)).2) (hopBack g).2 := by
  apply e.next
  intro i h
  let p := (thin g).1
  let L := (thin g).2
  let c := nextCmd g
  have m : i < p.1.1.1.1.1 := h.trans_eq t.symm
  have r := (e.faces v f).flags (fun j => (show TrueDepth (thinPile (g.2 j)) from
    ⟨(v j).head,(v j).below⟩)) p c i
  have b : afterPop (flags p L c i) = thinPile ((hopBack g).2 i) :=
    (round_pop p L c m).symm.trans (congrArg (fun z : Cabinet F => z.2 i) (round_eq g))
  have d : Delta (thinPile (g.2 i)) (thinPile ((hopBack g).2 i)) := by
    have t₀ := delta_step (z:=g) i (h.trans_eq t.symm)
    exact ⟨t₀.incr,t₀.decr,fun j p y => congrArg thinFrame (t₀.loose j p y)⟩
  rw [round_pop _ _ _ m]
  apply Valid.thick
  rw [← b] at d ⊢
  refine (e.valid i h).thin.fresh (later_ok _ _) d r.len r.height (fun m₀ => r.add ?_ m₀)
  rw [flags_in p L c m] at m₀ ⊢
  exact no_pop _ _ _ _ _ m₀

end NR15.Chamber.Vault

