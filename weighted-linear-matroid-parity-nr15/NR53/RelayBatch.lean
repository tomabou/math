import NR53.RelayToward
import NR53.AlarmMapped
import NR53.RelayFire
import NR53.RelayTrace
import NR53.AlarmMapCost

/-! A scalar change can be emitted from the speed already cached and the new direction. The old and new rates alone decide whether a source update is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r s t w c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}
variable {b₀ : Initial} {ops : Mem Order} {board : Mem (Held.Frame F)} {ref : Mem (Front.Drive F)}
variable {b : Bool} {s₀ : Status}
open Front

section
variable {N : ℕ}
variable {S : Status} {board₀ : Grid F} {v₁ v₂ : ℤ}

def switchTag (v₁ v₂ : ℤ) : ℕ :=
  if v₁ = -1 then (if v₂ = -1 then 0 else 1) else (if v₂ = -1 then 1 else 0)
def unused : Routing := (fun _ => 0,fun _ => 0,fun _ => 0)
def point (b : Bool) (i : ℕ) (v₁ v₂ : ℤ) : Order :=
  ((switchTag v₁ v₂,b,i,i+1),v₂,0,unused)

theorem point_tag (b : Bool) (i : ℕ) (v₁ v₂) :
    tag (point b i v₁ v₂) = 0 ∨ tag (point b i v₁ v₂) = 1 := by
  unfold tag point switchTag
  split_ifs <;> simp

theorem point_after (S : Status) (a : Front.Drive F) (b : Bool) (i : ℕ) (v₁ v₂) :
    after S (point b i v₁ v₂) a = (S.1,retune S.2.1 b (i,i+1) v₂,S.2.2) := by
  rcases point_tag b i v₁ v₂ with g|g <;> simp only [after,g,↓reduceIte,Nat.one_ne_zero] <;> rfl

theorem point_test (l : i < sources u b) (e : S.2.1 b i = v₁) (r : Rate v₂) :
    Pilot.Test u S (point b i v₁ v₂) a n board₀ := by
  rcases point_tag b i v₁ v₂ with g|g
  · rw [Pilot.Test,ite_eq_left g]
    refine ⟨l,r,reuse_ok ?_⟩
    intro j p t
    change i ≤ j at p
    change j < i+1 at t
    have : j = i := by omega
    subst j
    change S.2.1 b i = -1 ↔ v₂ = -1
    rw [e]
    change switchTag v₁ v₂ = 0 at g
    unfold switchTag at g
    split_ifs at g <;> simp_all
  · rw [Pilot.Test,ite_eq_right (by omega : tag (point b i v₁ v₂) ≠ 0),ite_eq_left g]
    refine ⟨l,r,?_⟩
    change v₂ = -1 ↔ S.2.1 b i ≠ -1
    rw [e]
    change switchTag v₁ v₂ = 1 at g
    unfold switchTag at g
    split_ifs at g <;> simp_all

theorem always_rate (a : Front.Drive F) (b : Bool) (i : ℕ) : Rate (frontSpeed a b i) := by
  unfold frontSpeed rateAt Rate
  split_ifs <;> omega

theorem point_toward (l : i < sources u b) (v₁) (a : Front.Drive F) :
    tag (point b i v₁ (frontSpeed a b i)) ≠ 2 ∧
    ∀ c, Toward (point b i v₁ (frontSpeed a b i)) c (expected u c a) := by
  refine ⟨by rcases point_tag b i v₁ (frontSpeed a b i) with h|h <;> omega,?_⟩
  intro c _ e
  change b = c at e
  subst c
  change frontSpeed a b i = -1 ↔ i ∈ expected u b a
  simp [expected,l]

end

/-! Concrete linear scan for a common step. First update the row bank, including the special source, then the column bank. Emit the jump exactly once. -/
section
variable {y₀ : Cabinet F} {Y : Finset ℕ} {M : Finset (Fin n)} {A : Fin n → Prop}
variable {N : ℕ}
variable {S : Status} {board₀ : Grid F}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P₀ : H → FamilyOut F (Fin n)}
variable {A A' : Twin (Mem ℤ)}

abbrev Cache := Twin (Mem ℤ)
abbrev Block := Cache × Order

def starter (a : Front.Drive F) : Initial :=
  ((a.1.1.1.2+1,a.1.1.1.1,a.2.2.1),
    tab 0 (a.1.1.1.2+1) (fun i => if i = a.1.1.1.2 then a.2.1 else a.1.2 i),
    a.1.2)
def clear : Cache := (fun _ => 0,fun _ => 0)
def preset (a : Front.Drive F) (z : MapData F) : Block :=
  ((tab 0 (a.1.1.1.2+1) (fun i => if i = a.1.1.1.2 then -1 else rateAt z i),
    tab 0 a.1.1.1.1 (rateAt z)),fire a z)
abbrev blockOf (a : Front.Drive F) := preset a (rootMap a)
def meter (m k : ℕ) (A A' : Cache) :=
  if k < m then point true k (A.1 k) (A'.1 k)
  else point false (k-m) (A.2 (k-m)) (A'.2 (k-m))
def issue (m n k : ℕ) (A : Cache) (U : Block) :=
  if k < m+n then meter m k A U.1 else U.2
def change (u : Plan) (k : ℕ) (A : Cache) (a : Front.Drive F) :=
  issue (rows u) (cols u) k A (blockOf a)

def number (u : Plan) (b : Bool) (j : ℕ) := if b then j else rows u + j

theorem first_waiting (a : Front.Drive F) :
    Waiting (boot (starter a)).1 (view (fresh (starter a))) a := by
  refine ⟨⟨rfl,rfl⟩,?_,le_rfl⟩
  intro b i l
  change side (starter a).2 b i = _
  cases b
  · simp [starter,side,frontPrice]
  · change i < a.1.1.1.2+1 at l
    simp [starter,side,frontPrice,tab_in _ _ l]

theorem number_lt (l : i < sources u b) : number u b i < rows u + cols u := by
  cases b
  · exact Nat.add_lt_add_left l _
  · exact lt_of_lt_of_le (show i < rows u from l) (Nat.le_add_right _ _)

theorem number_inj {c : Bool} (l : i < sources u b) (r : j < sources u c)
    (e : number u b i = number u c j) : b = c ∧ i = j := by
  cases b <;> cases c <;> simp only [number,↓reduceIte,Bool.false_eq_true] at e
  · exact ⟨rfl,Nat.add_left_cancel e⟩
  · have : j < rows u := r;omega
  · have : i < rows u := l;omega
  · exact ⟨rfl,e⟩

theorem coord (l : i < rows u + cols u) :
    ∃ b j, j < sources u b ∧ i = number u b j := by
  by_cases v : i < rows u
  · exact ⟨true,i,v,rfl⟩
  · exact ⟨false,i-rows u,show i-rows u < cols u by omega,(Nat.add_sub_of_le (by omega)).symm⟩

theorem block_speed (e : shape u a) : Same u (side (blockOf a).1) (frontSpeed a) := by
  intro b i l
  cases b
  · have h := l.trans_eq e.2
    simp [blockOf,preset,side,tab_in _ _ h,frontSpeed]
  · have h := l.trans_eq e.1
    simp [blockOf,preset,side,tab_in _ _ h,frontSpeed]

theorem change_at (e : shape u a) (l : i < sources u b) :
    change u (number u b i) A a = point b i (side A b i) (frontSpeed a b i) := by
  rw [change,issue,ite_eq_left (number_lt l),← block_speed e b i l]
  cases b
  · simp [number,meter,side]
  · have r : i < rows u := l
    simp [number,meter,side,r]

theorem change_end : change u (rows u+cols u) A a = launch a := by
  rw [change,issue,ite_eq_right (lt_irrefl _)]
  rfl

/-! Each address has a unique slot in the common scan. Before that slot the cached speed is still current. After that slot it agrees with the next guide. -/
def replay (u : Plan) (a : Front.Drive F) (S : Status) (A : Cache) :=
  scan S (fun i s => after s (change u i A a) a)

theorem replay_advance (e : shape u a) (l : i < sources u b) (S : Status) (A : Cache) :
    replay u a S A (number u b i+1) =
    let s := replay u a S A (number u b i)
    (s.1,retune s.2.1 b (i,i+1) (frontSpeed a b i),s.2.2) := by
  change after (replay u a S A (number u b i)) (change u (number u b i) A a) a = _
  rw [change_at e l,point_after]

theorem replay_state (e : shape u a) (S : Status) (A : Cache) (r : k ≤ rows u + cols u) :
    (replay u a S A k).1 = S.1 ∧ (replay u a S A k).2.2 = S.2.2 ∧
    ∀ b i, i < sources u b → (replay u a S A k).2.1 b i =
      if number u b i < k then frontSpeed a b i else S.2.1 b i := by
  induction k with
  | zero => simp [replay,scan]
  | succ k ih =>
    obtain ⟨q,p,l,hk⟩ := coord (show k < rows u + cols u from r)
    obtain ⟨w,s,t⟩ := ih (by omega)
    subst k
    rw [replay_advance e l]
    refine ⟨w,s,?_⟩
    intro c j g
    simp only [retune,t c j g]
    by_cases u' : number u c j = number u q p
    · obtain ⟨rfl,rfl⟩ := number_inj g l u'
      simp
    · have y : ¬(c = q ∧ p ≤ j ∧ j < p+1) := by
        rintro ⟨rfl,l,h⟩
        have : p = j := by omega
        exact u' (by rw [this])
      rw [ite_eq_right y]
      split_ifs <;> first | rfl | omega

theorem replay_test (e : shape u a) (z : Same u S.2.1 (side A)) (l : i < rows u + cols u)
    (B : Grid F) (n : ℕ) :
    Pilot.Test u (replay u a S A i) (change u i A a) a n B := by
  obtain ⟨b,j,h,rfl⟩ := coord l
  rw [change_at e h]
  apply point_test h _ (always_rate a b j)
  rw [(replay_state e S A l.le).2.2 b j h,ite_eq_right (lt_irrefl _),z b j h]

theorem change_toward (e : shape u a) (A : Cache) (l : i < rows u + cols u) :
    tag (change u i A a) ≠ 2 ∧ ∀ b, Toward (change u i A a) b (expected u b a) := by
  obtain ⟨b,j,h,rfl⟩ := coord l
  rw [change_at e h]
  exact point_toward h _ _

theorem replay_ready (e : Waiting u S a) (A : Cache) :
    Waiting u (replay u a S A (rows u + cols u)) a ∧
    Same u (replay u a S A (rows u + cols u)).2.1 (frontSpeed a) := by
  obtain ⟨x,y,z⟩ := replay_state e.1 S A le_rfl
  refine ⟨⟨e.1,by rw [x]; exact e.2.1,by rw [y];exact e.2.2⟩,?_⟩
  intro b i h
  rw [z b i h,ite_eq_left (number_lt h)]

def period (u : Plan) := rows u + cols u + 1

theorem replay_next (w : Look R y₀ P₀) (e : Waiting u S (armed y₀)) (A : Cache) :
    Waiting u (replay u (armed y₀) S A (period u)) (armed (hopBack y₀)) ∧
    Same u (replay u (armed y₀) S A (period u)).2.1 (side (blockOf (armed y₀)).1) := by
  let a := armed y₀
  change Waiting u (after (replay u a S A (rows u + cols u))
      (change u (rows u + cols u) A a) a) (armed (hopBack y₀)) ∧
    Same u (after (replay u a S A (rows u + cols u))
      (change u (rows u + cols u) A a) a).2.1 (side (blockOf a).1)
  rw [change_end]
  exact ⟨launch_next w (replay_ready e A).1,(block_speed e.1).symm⟩

/-! An exact block may be preceded by arbitrary table updates. These extra iterations issue a price request at the source row. No legality proof or matrix is encoded in the order. -/
section
variable {raws : Mem (Grid F)} {m₀ n₀ : ℕ} {j₀ : ℕ}

def skipOne : Order := ((3,true,0,0),0,0,unused)

def Checked (b : Initial) (ops : Mem Order) (ref : Mem (Front.Drive F))
    (m n : ℕ) (raws : Mem (Grid F)) (l r : ℕ) :=
  ∀ i, l ≤ i → i < r →
    Pilot.Test (boot b).1 (model b ops ref i) (ops i) (ref i) n (Held.signed m (raws i))

def Copies (u : Plan) (ops : Mem Order) (ref : Mem (Front.Drive F))
    (j : ℕ) (A : Cache) (a : Front.Drive F) :=
  ∀ k < period u, ops (j+k) = change u k A a ∧ ref (j+k) = a

theorem model_succ (b : Initial) (ops : Mem Order) (ref : Mem (Front.Drive F)) (i : ℕ) :
    model b ops ref (i+1) = after (model b ops ref i) (ops i) (ref i) := rfl

theorem skip_many (l : i ≤ j) (t : ∀ k, i ≤ k → k < j → ops k = skipOne)
    (v : 0 < rows (boot b₀).1) :
    model b₀ ops ref j = model b₀ ops ref i ∧ Checked b₀ ops ref m₀ n₀ raws i j := by
  constructor
  · induction j,l using Nat.le_induction with
    | base => rfl
    | succ k r ih =>
      rw [model_succ,t k r (by omega)]
      exact ih (fun _ x y => t _ x (by omega))
  · intro k r p
    rw [t _ r p]
    exact v

theorem Copies.snap (v : Copies (boot b₀).1 ops ref j A a) (l : k ≤ period (boot b₀).1) :
    Relay.model b₀ ops ref (j+k) =
      replay (boot b₀).1 a (Relay.model b₀ ops ref j) A k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,model_succ,(v k l).1,(v k l).2,ih (by omega)]
    rfl

theorem Copies.safe (v : Copies (boot b₀).1 ops ref j A (armed y₀))
    (e : Waiting (boot b₀).1 (model b₀ ops ref j) (armed y₀))
    (p : Same (boot b₀).1 (model b₀ ops ref j).2.1 (side A))
    (w : Look R y₀ P₀) (m : m₀ = rows (boot b₀).1)
    (g : Between (armed y₀) (raws (j+(rows (boot b₀).1+cols (boot b₀).1)))) :
    Checked b₀ ops ref m₀ (n+1) raws j (j+period (boot b₀).1) := by
  intro k r l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le r
  have t := Nat.lt_of_add_lt_add_left l
  rw [v.snap t.le,(v i t).1,(v i t).2]
  rcases Nat.lt_or_eq_of_le (show i ≤ rows (boot b₀).1 + cols (boot b₀).1 from
    Nat.le_of_lt_succ t) with d|rfl
  · exact replay_test e.1 p d _ _
  rw [change_end,m]
  exact launch_test w (replay_ready e A).1 (replay_ready e A).2 g

end

end

end NR53.Alarm.Relay
