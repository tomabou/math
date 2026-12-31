import Rank2.Forest.Boolean
import Rank2.Forest.Observe

/-! A thin elimination followed by explicit tests of the inverse
returns a known column embedding and the selected inverse array. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Thin
open Elim Code Run

abbrev Choice (J : Type) := Σ r : ℕ, Fin r ↪ J

variable {I J K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Wire} {g : Gauge K} {x : A K}
    {n w H h u : ℕ} {M : Matrix I J K} {m : Code A (Mat I J)} {p : Solve I J}

def parse (p : Solve I J) (m : Code A (Mat I J)) :
    Flow A (fun _ : Choice J => Both A (Answer I J)) :=
  .keep (.seq m p) ((Position.select entries).bind fun U =>
    .label ⟨_,embedding U⟩)

def Parsed (x : A K) (M : Matrix I J K) (q : Choice J) (y : Both A (Answer I J) K) :=
  ∃ (P : Matrix J I K) (f : Fin q.1 ↪ I), Pinned M P f q.2 ∧ y = (x,q.1,P)

theorem parsed (hp : Gauss p w n H) (hm : Expr g m x M u h) :
    Arrives g (parse p m) x (Parsed x M)
      (u+inspectW (Fintype.card I) (Fintype.card J) w) (inspectH n H h) := by
  obtain ⟨r,P,hr,hv⟩ := hp K g h M hm.2
  obtain ⟨f,hf⟩ := pin_static hv (actual_pattern P)
  have he : (nonzero (actualFlags P)).card = r := by
    obtain ⟨a,c,hc⟩ := hv
    exact nonzero_size hc (actual_pattern P)
  subst r
  have ht := Position.selected (entries_meets x (nonzero (actualFlags P)).card P g)
  unfold parse
  refine (Arrives.keep (seq_meets hm.1 hr) (Arrives.bind (v := 0) (b := 0) ht ?_)).weaken
    (by unfold inspectW; omega) (by unfold inspectH; omega)
  rintro _ _ ⟨rfl,rfl⟩
  exact Arrives.label ⟨P,f,hf,rfl⟩

def identify (p : Solve I J) (m : Code A (Mat I J)) :
    Select A (Choice J) :=
  (parse p m).bind fun q => .send q .fst

theorem identified (hp : Gauss p w n H) (hm : Expr g m x M u h) :
    Selects g (identify p m) x
      (fun q => q.1 ≤ Fintype.card I ∧ Space.Hits M q.2)
      (u+inspectW (Fintype.card I) (Fintype.card J) w) (inspectH n H h) := by
  unfold identify Selects
  refine ((parsed hp hm).bind (v := 0) (b := 0) ?_).weaken le_rfl
    (max_eq_left (Nat.zero_le _)).le
  rintro q _ ⟨P,f,hf,rfl⟩
  exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩
    ⟨⟨by simpa using Fintype.card_le_of_embedding f,Space.pivot_hits hf⟩,rfl⟩

end Rank2.Forest.Thin
