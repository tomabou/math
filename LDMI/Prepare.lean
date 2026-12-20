import LDMI.Minimum

/-! Preparation of a global or internal search. One iteration examines
all maximal labels and expands one whose price is zero, if any. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {t T : Wood V} {x y i j k h b u v g : V} {z : Site V} {U : V → Menu V}
  {base : V} {w : Sweep V} {n : ℕ}
set_option linter.unusedSectionVars false

structure Waiting (I : Problem V K W) (r : State V K W) (z : Site V) (U : V → Menu V) : Prop
    extends Focus I r z where
  roomSize : Space I r z
  menus : Equipped I.f r U (z.labels r)
  run : z.running r

def Sweep.peel (w : Sweep V) (base : V) (f : Frame V) (z : Site V)
    (_ : ℕ) (r : State V K W) :=
  let b := w.select (fun i => i ∈ z.top r ∧ r.d.q i = 0) base
  if b ∈ z.top r ∧ r.d.q b = 0 then r.expand f b else r

def Sweep.prepare (w : Sweep V) (base : V) (f : Frame V) (z : Site V) (r : State V K W) :=
  descend (w.peel base f z) (Fintype.card V) r

theorem Sweep.ignore {p : ℕ → State V K W → State V K W}
    (h : ∀ i, p i r = r) (n : ℕ) : descend p n r = r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [descend,h,ih]

theorem Waiting.peel_aux (a : Waiting I R z U) (p : Peeling I z r R)
    (fuel : (z.labels R).card ≤ n) (w : Sweep V) (base : V) :
    let Q := descend (w.peel base I.f z) n R
    Peeling I z r Q ∧ Launch I Q z U := by
  induction n generalizing R with
  | zero =>
    refine ⟨p,⟨a.toFocus,a.roomSize,a.menus,?_,a.run⟩⟩
    intro i hi
    have e : i ∈ z.labels R := z.top_sub R hi
    have := card_pos.mpr (show (z.labels R).Nonempty from ⟨i,e⟩)
    omega
  | succ n ih =>
    let b := w.select (fun i => i ∈ z.top R ∧ R.d.q i = 0) base
    by_cases hit : b ∈ z.top R ∧ R.d.q b = 0
    · have e : Unwrap I R z b := ⟨⟨a.toOrdinary,z.top_cut R hit.1,hit.2⟩,a.opened,hit.1⟩
      rw [descend,show w.peel base I.f z n R = R.expand I.f b from if_pos hit]
      exact ih ⟨e.result,e.space a.roomSize,e.equip a.menus,e.running a.run⟩ (p.snoc e)
        (by have := card_lt_card e.strict; omega)
    · rw [Sweep.ignore (p := w.peel base I.f z) (r := R) (fun _ => if_neg hit)]
      refine ⟨p,⟨a.toFocus,a.roomSize,a.menus,?_,a.run⟩⟩
      intro i hi
      refine (a.valid.pos _ (z.top_cut _ hi)).lt_of_ne ?_
      intro eq
      exact hit (w.selected (p := fun i => i ∈ z.top R ∧ R.d.q i = 0) base ⟨i,hi,eq.symm⟩)

theorem Waiting.prepare (a : Waiting I r z U) (w : Sweep V) (base : V) :
    Peeling I z r (w.prepare base I.f z r) ∧ Launch I (w.prepare base I.f z r) z U :=
  a.peel_aux (.refl a.toFocus) (card_le_univ _) w base

theorem Pending.waiting {J : Finset V} (a : Pending I r J U) (big : Roomy I.f)
    (hh : h ∈ J) (bottom : ∀ k ∈ J, k ∉ r.d.inside h) :
    Waiting I r (.inner h) U := by
  have g := a.start hh bottom
  exact ⟨g.focus,g.space big h,g.local_equip,a.positive _ hh⟩

end LDMI
