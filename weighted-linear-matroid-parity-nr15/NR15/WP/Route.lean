import NR15.WP.Issue

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}

namespace Source

def request (c : Params) (r : Reply F) (x : Duo F) : Args F :=
  ((c,false,r),probe x)

theorem needed_iff (s : Desk n conf root L p r₀) :
    needed (request conf r₀ pair) = true ↔ p.key (name pair.1) ≠ p.key (name pair.2) := by
  change (true && decide (Heap.label conf.1.1 r₀.2.1 (name pair.1) ≠
      Heap.label conf.1.1 r₀.2.1 (name pair.2))) = true ↔ _
  simp [s.clean.key]

theorem step (z : Hub F) (e : update (request conf r₀ pair) = (((conf,z),k),WP.blank F)) :
    transducer F conf B ((),false,r₀) [probe pair] ((),z) k := by
  have w : act F conf B (conf,false,r₀) (some (probe pair)) (WP.blank F) (conf,z) k :=
    ⟨rfl,_,e,rfl⟩
  exact Play.next w (Play.done _)

theorem skip (s : Desk n conf root L p r₀)
    (h : p.key (name pair.1) = p.key (name pair.2)) :
    transducer F conf B ((),false,r₀) [probe pair] ((),false,r₀) 0 := by
  apply step
  rw [update,ite_eq_right (mt (needed_iff s).mp (not_not.mpr h))]
  rfl

theorem merged (s : Desk n conf root L p r₀)
    (h : p.key (name pair.1) ≠ p.key (name pair.2))
    (t : (test conf.2 pair).2 = 0) :
    transducer F conf B ((),false,r₀) [probe pair]
      ((),false,r₀.1,Heap.join conf.1.1 r₀.2.1 (name pair.1) (name pair.2),r₀.2.2)
      (waitTime conf pair) := by
  apply step
  rw [update,ite_eq_left ((needed_iff s).mpr h)]
  unfold respond
  dsimp only
  rw [ite_eq_left (show (test (strip (request conf r₀ pair))
    (pairAt (request conf r₀ pair))).2 = 0 from t)]
  rfl

theorem achieved (s : Desk n conf root L p r₀)
    (h : p.key (name pair.1) ≠ p.key (name pair.2))
    (t : (test conf.2 pair).2 ≠ 0) :
    transducer F conf B ((),false,r₀) [probe pair]
      ((),true,(r₀.1.1,test conf.2 pair),r₀.2)
      (waitTime conf pair) := by
  apply step
  rw [update,ite_eq_left ((needed_iff s).mpr h)]
  unfold respond
  dsimp only
  rw [ite_eq_right (show (test (strip (request conf r₀ pair))
    (pairAt (request conf r₀ pair))).2 ≠ 0 from t)]
  rfl

theorem halt (r : Reply F) :
    act F conf B (conf,true,r) none (done r) (conf,true,r) 0 :=
  ⟨rfl,_,rfl,rfl⟩

end Source

end NR15.WP
