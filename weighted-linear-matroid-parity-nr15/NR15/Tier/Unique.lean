import NR15.Tier.EvenMatch
import NR15.Tier.Reindex

/-!
An ordinary complete basis, for *any* assigned costs, is forced to be
the initial one. This is proved for exactly the even array emitted by
the machine.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum NR53.Skew
variable {F W : Type} [Field F] [DecidableEq W]
  {x : Input F} {K : Matrix (B x) W F} {f : B x ⊕ W → F}
  {leg : Y x → B x ⊕ W}
  (p : Represents x K f leg (locY x)) (T : Selection (even x).pairs)

include p in
omit [DecidableEq W] in
theorem restrict_represents :
    Represents x K f (leg ∘ indexLeg T) (locY x ∘ indexLeg T) :=
  ⟨p.height, fun j => p.fits (indexLeg T j), p.unique.comp (indexLeg_inj T), p.test,
   fun j => p.blackSlot (indexLeg T j), fun j => p.whiteSlot (indexLeg T j),
   fun j => p.contactAt (indexLeg T j), fun j => p.whiteAt (indexLeg T j)⟩

def cut (K : Matrix (B x) W F) (leg : Y x → B x ⊕ W) :=
  data (table false K 0) (tag (oldSet T) False (leg ∘ indexLeg T))

omit [DecidableEq W] in
theorem cut_empty (k : Sel (oldSet T) False (Legs T)) :
    cut T K leg (extra (B x)) k = 0 := by
  rcases k with (⟨i,c⟩|⟨u,c⟩|y)
  · cases c <;> simp [cut, data, tag, eRow, dRow, extra]
  · exact False.elim u.property
  · cases h : leg (indexLeg T y) <;> simp [cut, data, tag, extra, raw, dRow, h, table]

include p in
theorem cut_matches (i : B x ⊕ B x) (k : Sel (oldSet T) False (Legs T)) :
    cut T K leg (inl i) k =
      selected (even x).matrix T (rowAxis x i) (column T k) := by
  rcases k with (⟨j,c⟩|⟨u,c⟩|y)
  · change _ = (even x).matrix _ (initialPair x j.val,c)
    rw [even_at]
    have a : 2*(initialPair x j.val).val+c.toNat < 2*black x := by
      cases c <;> simp [initialPair] <;> omega
    rw [evenValue]
    simp only [ite_eq_left a]
    rcases i with t|t <;> cases c <;>
      simp [cut, data, tag, rowAxis, unit, eRow, dRow, Pi.single_apply, initialPair,
        Fin.ext_iff] <;> try split_ifs
    all_goals first | rfl | omega | simp_all
  · exact False.elim u.property
  · have a := match_candidate (U := oldSet T) (restrict_represents p T) y (inl i)
    have b : cut T K leg (inl i) (inr (inr y)) =
        data (table (white x) K f) (tag (oldSet T) (white x = true) (leg ∘ indexLeg T))
          (inl i) (inr (inr y)) := by
      cases i <;> cases h : leg (indexLeg T y) <;> simp [cut, data, tag, raw, h, table]
    rw [b, ← a]
    rfl

variable [Fintype W]

def NoNeutral (K : Matrix (B x) W F) (leg : Y x → B x ⊕ W) : Prop :=
  ∀ T : Selection (even x).pairs, ∀ [Fintype (Legs T)],
    Function.Injective (leg ∘ indexLeg T) → Nonempty (Legs T) →
      ¬ Regular ((bipartite K).submatrix (leg ∘ indexLeg T) (leg ∘ indexLeg T))

include p in
theorem unique (none : NoNeutral K leg) (free : Free (even x).matrix T)
    (size : 2*T.card = (even x).rows) : T = seedSet x := by
  classical
  let : Fintype (Legs T) := Fintype.ofFinite _
  let : Fintype (Sel (oldSet T) False (Legs T)) := Fintype.ofFinite _
  obtain ⟨v,h⟩ := exists_response (F := F) (nullspace (bipartite (cut T K leg)))
  have read := extra_read T (cut_matches p T) (cut_empty T) free size h
  have mono : MonoTrial false (0 : B x ⊕ W → F) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have t := unique_trial (K := K) (U := oldSet T) (leg := leg ∘ indexLeg T)
    (q := False) (fun c => False.elim c) mono h (none T)
  obtain ⟨emp,all,_⟩ := t.mp read
  exact seed_of_empty T all emp

end NR15.Tier.Builder
