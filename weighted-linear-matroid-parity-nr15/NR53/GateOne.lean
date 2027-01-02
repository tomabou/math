import NR53.TierRoot

/-! P.26. One exact shortest augmentation suffices on a direct rectangular instance with two free unit columns. A failed search certifies the negative case. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Rack
open Matrix Finset Module Ordinary Skew
variable {F : Type} [Field F] {r p k : ℕ} {I : Type*}
namespace Loom
open Fan Route
variable [DecidableEq F] {x : Loom F}

section

def one (x : Loom F) := ((HI.first F).run x.state).2

omit [Field F] [DecidableEq F] in
theorem positive (x : Loom F) (s : x.s = 2) : 0 < x.r := by unfold r; omega

theorem one_spec (h : x.s = 2) : x.From x.r x.one := by
  let z := (HI.first F).run x.state
  have v : Valid x.state := valid x.tray x.sized
  have e : Len.Report x.state x.r z := (HI.first F).ok x.state v (x.positive h)
  have s : (singles x.state).card = 2 := by
    rw [state,loose_mask]; exact (loose_count x).trans h
  change Exit x.state.1 x.state.2 x.r z.2
  by_cases c : z.1 ≤ x.r
  · have u := (e.hit c).1
    have k := u.gain v
    have l : Best (x.state.1,z.2) := by
      intro K q
      have b := q.card_le
      have r : 2*(x.state.1.decode x.state.2.1).card + (singles x.state).card = x.state.1.rows := v.2
      rw [s] at r
      change 2 * K.card ≤ x.state.1.rows at b
      change K.card ≤ (x.state.1.decode z.2.1).card
      omega
    exact ⟨u.1,u.2.1,Or.inl l,by unfold pairsAt; omega,fun l => by unfold pairsAt at l; omega⟩
  · have g := e.complete v le_rfl (lt_of_not_ge c)
    rw [e.miss (lt_of_not_ge c)]
    exact ⟨v,Subset.rfl,Or.inl g,le_rfl,fun _ => rfl⟩

variable {J : Type} [Fintype J] [DecidableEq J] {d : Fan J (Fin x.a) (Fin x.h)}
  {B : Matrix J J F} {m : Format J (Key (Fin x.a) (Fin x.h)) F B x.2.1}
  {o : x.Index d} {a : ArrayFor d (Fin x.c) x.tray}

theorem Describes.one (v : Describes x d o a m) (alt : Alt B) (h : x.s = 2) :
    BestRoot a B x.one := v.last alt (one_spec h)

theorem Describes.both (v : Describes x d o a m) (alt : Alt B) (h : x.s = 2) :
    x.left x.one = ∅ ↔ a.reaches B ∅ := by
  obtain ⟨_,f,r,k⟩ := v.one alt h
  refine ⟨fun l => ⟨empty_subset _,x.pureChoices x.one,x.picked x.one,f,l ▸ r⟩,fun w => ?_⟩
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (k ∅ w))

end

/-! The rectangular construction, including all scalar token writes, is paid by the same call that recovers the witness. -/
theorem paid_one (x : I → Loom F) (s : ∀ i, (x i).s = 2) :
    Paid F x (fun i => (x i).one) (fun i => HI.runTime (x i).baseInput) := by
  have l := HI.load_bound (fun i => (x i).state)
  have u := prepared x l.budget (fun i => ⟨l.rows i,l.cols i,l.box i⟩)
  exact u.seq (HI.paid_first _ (fun i => valid (x i).tray (x i).sized)
    (fun i => (x i).positive (s i))).snd

end Loom

end NR53.Rack
