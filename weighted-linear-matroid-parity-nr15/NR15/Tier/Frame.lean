import NR15.Tier.Uncopy
import NR15.Tier.Unique
import NR15.Tier.Width
import NR15.Tier.Reweight

/-! The ordinary family over the actual array of pair IDs. The vectors
are specifications for testing a computed profile. Only their lines
matter, so there is no reliance on any particular normalization. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum NR53.Skew
open scoped Classical
variable {F W : Type} [Field F] [Fintype W] [DecidableEq W]
  {x : Input F} {K : Matrix (B x) W F} {f : B x ⊕ W → F}
  {leg : Y x → B x ⊕ W}

abbrev Labels (x : Input F) := Selection (even x).pairs

def mask (T : Labels x) := toggles (oldSet T) (indexLeg T)

abbrev Local (T : Labels x) := Rows (B x) ⊕ Sel (oldSet T) (white x = true) (Legs T)

def localForm (K : Matrix (B x) W F) (f : B x ⊕ W → F) (leg : Y x → B x ⊕ W)
    (T : Labels x) : Matrix (Local T) (Local T) F :=
  ordinary (white x) K f (oldSet T) (white x = true) (leg ∘ indexLeg T)

def lineVec (K : Matrix (B x) W F) (f : B x ⊕ W → F) (leg : Y x → B x ⊕ W)
    (T : Labels x) : Local T → F :=
  Classical.choose (exists_response (F := F) (nullspace (localForm K f leg T)))

theorem lineVec_response (T : Labels x) :
    Response F (nullspace (localForm K f leg T)) (lineVec K f leg T) :=
  Classical.choose_spec (exists_response (F := F) (nullspace (localForm K f leg T)))

def family (K : Matrix (B x) W F) (f : B x ⊕ W → F) (leg : Y x → B x ⊕ W)
    (T : Labels x) : Ambient (B x) (Y x) → F :=
  diagram F (copies (oldSet T) (white x) (indexLeg T)) (lineVec K f leg T)

def wanted (K : Matrix (B x) W F) (f : B x ⊕ W → F) (leg : Y x → B x ⊕ W) :=
  report F (white x) leg ∘ family K f leg

def Legal (T : Labels x) (leg : Y x → B x ⊕ W) :=
  Valid (oldSet T) (white x = true) (leg ∘ indexLeg T) (white x)

theorem family_size (T : Labels x) (live : family K f leg T ≠ 0) :
    T.card + (if white x then 1 else 0) = black x ∨
      T.card + (if white x then 1 else 0) = black x + 1 := by
  have n : lineVec K f leg T ≠ 0 := fun e => live (by rw [family,e,map_zero])
  exact size_live T (white x = true) (lineVec_response T) n

theorem family_small (pos : 0 < black x) (T : Labels x) (live : family K f leg T ≠ 0) :
    T.card ≤ (even x).rows := by
  have a := family_size T live
  change _ ≤ 2 * black x
  omega

theorem wanted_invalid (T : Labels x) (bad : ¬Legal T leg) : wanted K f leg T = 0 :=
  report_invalid bad (lineVec_response T)

theorem wanted_valid (T : Labels x) (good : Legal T leg) (mono : MonoTrial (white x) f)
    {v : Option (Legs T) → F}
    (g : Response F (nullspace (border
      ((bipartite K).submatrix (leg ∘ indexLeg T) (leg ∘ indexLeg T))
      (f ∘ leg ∘ indexLeg T))) v) :
    ∃ t : F, t ≠ 0 ∧ wanted K f leg T =
      t • forgetTrial F _ (gather F (Option.map (leg ∘ indexLeg T)) v) :=
  report_valid good mono (lineVec_response T) g

def Model (x : Input F) (T : Labels x) :=
  padded (border (bipartite (contactMatrix x)) (probe x)) (mask T)

theorem family_lift (p : Represents x K f leg (locY x)) (T : Labels x) {v : Option (Site x) → F}
    (r : Response F (Model x T) v) :
    ∃ t : F, t ≠ 0 ∧ family K f leg T =
      t • embed (contactMatrix x) (white x) (probe x) v :=
  postpivot_lift (restrict_represents p T) (indexLeg_inj T) (lineVec_response T) r

end NR15.Tier.Builder
