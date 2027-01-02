import NR15.WP.Desk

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

def sourceEndpoints (r : Reply F) : Finset ℕ := {r.1.2.1-1,r.1.2.2-1}

def Hit (n : ℕ) (conf : Source.Params) (root : ℕ) (L : List (Action F))
    (p : Atlas R V A) (r : Reply F) (a b : Col F) :=
  ∃ W, Desk n conf root (L ++ W) p r ∧ p.Win a b W (sourceEndpoints r)

theorem Hit.swap (m : Hit n conf root L p r₀ a b) :
    Hit n conf root L p r₀ b a :=
  let ⟨_,t,w⟩ := m; ⟨_,t,w.swap⟩

theorem Hit.back (m : Hit n conf root L p r₀ a (b - t • a)) :
    Hit n conf root L p r₀ a b :=
  let ⟨_,v,w⟩ := m; ⟨_,v,w.back⟩

theorem Hit.exists (m : Hit n conf root L p r₀ a b) :
    ∃ P, Best R (Pair V A a b) P :=
  let ⟨_,_,h⟩ := m; h.exists

theorem Hit.distinct (m : Hit n conf root L p r₀ a b) : ¬Miss R V A a b :=
  let ⟨_,_,h⟩ := m; h.distinct

theorem Hit.pivot (m : Hit n conf root (L ++ [Atlas.take F i]) p r₀ (A i) b)
    (u : Fork R V a b i) (g : DP.Open R V A) : Hit n conf root L p r₀ a b := by
  obtain ⟨W,v,w⟩ := m
  exact ⟨_,by simpa using v,w.pivot u g⟩

theorem Hit.restore {f : Ref F} (m : Hit n conf root (L ++ [hold i f]) p r₀ a b)
    (g : DP.Open R V A) (u : p.Agrees i a) (v : p.Agrees i c) (w : Present R c)
    (r : ∀ j ∈ R, readAt A f j = c j) :
    Hit n conf root L p r₀ c b := by
  obtain ⟨W,t,y⟩ := m
  exact ⟨_,by simpa using t,y.restore g u v w r⟩

theorem Hit.alter (m : Hit n conf root L p r₀ a b) (g : DP.Open R V A)
    (u : p.Agrees i a) (r : ∀ j ∈ R, j ∉ (p.group i).part → d j = b j) :
    Hit n conf root L p r₀ a d :=
  let ⟨_,t,w⟩ := m; ⟨_,t,w.alter g u r⟩

def delayFee (p : Source.Params) (β : Bool) := (side p.2 β).1 / p.1.2 + 1

theorem delayFee_le (conf : Source.Params) (β : Bool) :
    delayFee conf β ≤ Source.load conf / conf.1.2 + 1 := by
  apply Nat.succ_le_succ; apply Nat.div_le_div_right
  cases β
  · exact le_max_right _ _
  exact le_max_left _ _

def waitTime (p : Source.Params) (pair : Duo F) :=
  Source.charge p.2 pair / p.1.2 + 1

theorem waitTime_le (conf : Source.Params) (pair : Duo F) :
    waitTime conf pair ≤ Source.load conf / conf.1.2 + 1 := by
  unfold waitTime Source.charge
  rcases max_choice (side conf.2 (kind pair.1)).1 (side conf.2 (kind pair.2)).1 with e|e <;>
    rw [e] <;> exact delayFee_le _ _

end NR15.WP
