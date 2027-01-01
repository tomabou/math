import FastLDMI.Global.Signal.Mark

/-! # Selected labels give exactly the children met by the real support -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder Badge
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)} {o : W ≃ U} {s : Slots U}
    {D : Finset V} {J : Finset U} {E : Finset W}


theorem token_empty (d : Ready P C x L X) (a : Surface P C x L) (s : Span C e)
    (n : Alt P.mat) (t : Honest P) (i : Names (x.m ∘ e))
    (u : Token P (region C x.m i.val) i.val x.q L X D j) :
    j = i.val ↔ ¬ ∃ v ∈ D, C v ∧ x.m v = i.val :=
  u.empty (d.named s i) (fun m _ w => embedded n t (a.named s i) m w)

theorem traced (d : Ready P C x L X) (a : Surface P C x L) (s : Span C e)
    (z : ∀ j, e (heads j).val = j.val)
    (n : Alt P.mat) (t : Honest P) (p : ∀ j, (d.family a s z).Label j)
    (v : ∀ i, Hit ((d.family a s z).item i) (heads i)
      (Outputs P x L e i) (cutMask (NamesAt x e) univ i)
      (Arms.parts (NamesAt x e) (localize e D) i) (p i).val) :
    Traced P C x L X D e ((d.family a s z).selected p) := by
  have tok (i) := token (X := X) a s z (p i).val (v i)
  have emp (i) := token_empty d a s n t i (tok i)
  constructor
  · intro y h
    have j := (Shelf.select_iff (x := y) rfl).mp h
    have k := tok (NamesAt x e y)
    change Token _ _ _ _ _ _ _ (e (Shelf.idx (p (NamesAt x e y)))) at k
    rw [j.1] at k; exact k
  · intro y h
    have j := (Shelf.select_iff (x := y) rfl).mp h
    refine of_not_not fun bad => j.2 (Subtype.ext (s.inj ?_))
    rw [z]
    exact (emp _).mpr bad
  intro i b c
  obtain ⟨u,rfl⟩ := s.fill _ c
  let v := NamesAt x e u
  refine ⟨Shelf.idx (p v),(Shelf.included _).mpr ?_,congrArg Subtype.val (Shelf.group (p v))⟩
  intro q
  exact (emp v).mp (by rw [q,z]) ⟨_,b,c,rfl⟩

end
end FastLDMI.Global.Signal
