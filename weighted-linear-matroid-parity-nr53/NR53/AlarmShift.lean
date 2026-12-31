import NR53.AlarmScalar
import NR53.SegLaws

/-! Lazy action on one target. The first field is the actual address, the second is its slope, and the third is the maximum reversed intercept plus the target's current progress. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}

abbrev Atom := ℕ × ℕ × ℤ
abbrev Triple (X : Type) := X × X × X
abbrev Tag := (Bool × Atom) × (Bool × ℕ) × Triple ℤ

def make {Y : Type} (f : ℕ → Y) : Triple Y := (f 0,f 1,f 2)
def get {Y : Type} (a : Triple Y) (i : ℕ) : Y :=
  if i = 0 then a.1 else if i = 1 then a.2.1 else a.2.2
def level (i : ℕ) := if i = 0 then 0 else if i = 1 then 1 else 2
def bucket (a : Atom) := level a.2.1
def seed : Atom := (0,0,0)
def neutral : Tag := ((false,seed),(false,0),0,0,0)
def force (a : Atom) : Tag := ((true,a),(false,0),0,0,0)
def change (s : ℕ) : Tag := ((false,seed),(true,s),0,0,0)
def advance (d : ℕ) : Tag := ((false,seed),(false,0),0,d,2*(d:ℤ))
def shift (t : ℤ) : Tag := ((false,seed),(false,0),t,t,t)

def act (u : Tag) (x : Atom) : Atom :=
  if u.1.1 then u.1.2
  else (x.1,if u.2.1.1 then u.2.1.2 else x.2.1,x.2.2 + get u.2.2 x.2.1)

def compose (u v : Tag) : Tag :=
  if u.1.1 then u
  else if v.1.1 then force (act u v.1.2)
  else ((false,seed),if u.2.1.1 then u.2.1 else v.2.1,
    make (fun i => get v.2.2 i + get u.2.2 (if v.2.1.1 then v.2.1.2 else i)))

@[simp] theorem level_eq (a : i < 3) : level i = i := by unfold level;split_ifs <;> omega
theorem level_lt (i : ℕ) : level i < 3 := by unfold level;split_ifs <;> omega
theorem get_make {Y : Type} (f : ℕ → Y) (i : ℕ) : get (make f) i = f (level i) := by
  unfold get make level;split_ifs <;> rfl
@[simp] theorem get_level {Y : Type} (f : Triple Y) (i : ℕ) : get f (level i) = get f i := by
  by_cases a : i = 0
  · simp [a]
  by_cases b : i = 1
  · simp [b]
  simp [level,get,a,b]

theorem neutral_act (x : Atom) : act neutral x = x := by
  simp [act,neutral,get]
theorem act_compose (u v : Tag) (x : Atom) : act (compose u v) x = act u (act v x) := by
  cases a : u.1.1 <;> cases b : v.1.1 <;> cases c : u.2.1.1 <;> cases d : v.2.1.1 <;>
    simp [act,compose,force,a,b,c,d,get_make,add_assoc]

theorem act_order {x y : Atom} (u : Tag) (a : bucket x = bucket y) (b : x.2.2 ≤ y.2.2) :
    bucket (act u x) = bucket (act u y) ∧ (act u x).2.2 ≤ (act u y).2.2 := by
  have t : get u.2.2 x.2.1 = get u.2.2 y.2.1 :=
    (get_level _ _).symm.trans ((congrArg (get u.2.2) a).trans (get_level _ _))
  unfold bucket at *
  cases e : u.1.1 <;> cases g : u.2.1.1 <;> simp [act,e,g,a,t,b]

end

/-! Each node stores an actual attaining record in each nonempty slope class. Equal scores need no perturbation, and the record index itself is kept separate from the integer score. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {A B : Set Atom} {x y : Atom} {u v : Tag}

section

abbrev Pick := Bool × Atom
abbrev Panel := Triple Pick
def none : Pick := (false,seed)
def choose (a b : Pick) : Pick :=
  if a.1 then if b.1 then if a.2.2.2 ≤ b.2.2.2 then b else a else a else b
def takeAt (i : ℕ) (x : Atom) : Pick := (decide (bucket x = i),x)

def Shows (a : Pick) (x : Atom) := a.1 = true ∧ x.2.2 ≤ a.2.2.2
def Sound (A : Set Atom) (i : ℕ) (a : Pick) := a.1 = true → a.2 ∈ A ∧ bucket a.2 = i

structure Ranks (A : Set Atom) (h : Panel) : Prop where
  valid : ∀ i < 3, Sound A i (get h i)
  covers : ∀ x ∈ A, Shows (get h (bucket x)) x

def singleton (x : Atom) := make (fun i => takeAt i x)
def join (h g : Panel) := make (fun i => choose (get h i) (get g i))

variable {a b : Pick} {h g : Panel}

theorem Sound.choose (e : Sound A i a) (f : Sound A i b) :
    Sound A i (Alarm.choose a b) := by unfold Alarm.choose;split_ifs <;> assumption

theorem Sound.mono (e : Sound A i a) (f : A ⊆ B) : Sound B i a :=
  fun v => ⟨f (e v).1,(e v).2⟩

theorem Shows.left (e : Shows a x) (b : Pick) : Shows (choose a b) x := by
  unfold choose Shows at *
  rw [ite_eq_left e.1]
  split
  · rename_i l
    split
    · exact ⟨l,le_trans e.2 (by assumption)⟩
    · exact e
  · exact e

theorem Shows.right (a : Pick) (e : Shows b x) : Shows (choose a b) x := by
  unfold choose Shows at *
  rw [ite_eq_left e.1]
  split
  · rename_i l
    split
    · exact e
    · exact ⟨l,e.2.trans (le_of_not_ge (by assumption))⟩
  · exact e

theorem good_singleton (x : Atom) : Ranks {x} (singleton x) := by
  constructor
  · intro i l
    simp [singleton,get_make,level_eq l,takeAt,Sound]
  · rintro _ rfl
    simp [singleton,get_make,bucket,takeAt,Shows]

theorem Ranks.join (s : Ranks A h) (t : Ranks B g) : Ranks (A ∪ B) (Alarm.join h g) := by
  constructor
  · intro i e
    rw [Alarm.join,get_make,level_eq e]
    exact ((s.valid i e).mono Set.subset_union_left).choose
      ((t.valid i e).mono Set.subset_union_right)
  · intro x e
    rw [Alarm.join,get_make,level_eq (show bucket x < 3 from level_lt _)]
    rcases e with l|l
    · exact (s.covers x l).left _
    · exact (t.covers x l).right _

end

/-! Three attaining records suffice even under a many-to-one change of slope. Within each old class the same offset was applied to every member. -/
section
variable {a b : Pick} {h g : Panel}

def transform (u : Tag) (j : ℕ) (a : Pick) :=
  if a.1 then takeAt j (act u a.2) else none

def forward (u : Tag) (h : Panel) := make (fun j =>
  choose (transform u j h.1) (choose (transform u j h.2.1) (transform u j h.2.2)))

theorem Sound.transform (v : Sound A i a) (u : Tag) (j : ℕ) :
    Sound (act u '' A) j (Alarm.transform u j a) := by
  cases e : a.1
  · simp [Alarm.transform,e,none,Sound]
  · intro l
    rw [Alarm.transform,ite_eq_left e] at l ⊢
    exact ⟨Set.mem_image_of_mem _ (v e).1,of_decide_eq_true l⟩

theorem Ranks.attains (s : Ranks A h) (e : x ∈ A) (u : Tag) :
    Shows (transform u (bucket (act u x)) (get h (bucket x))) (act u x) := by
  obtain ⟨l,t⟩ := s.covers x e
  have v := (s.valid _ (show bucket x < 3 from level_lt _) l).2
  have r := act_order u v.symm t
  rw [transform,ite_eq_left l]
  exact ⟨decide_eq_true r.1.symm,r.2⟩

theorem Ranks.forward (s : Ranks A h) (u : Tag) :
    Ranks (act u '' A) (Alarm.forward u h) := by
  constructor
  · intro j e
    rw [Alarm.forward,get_make,level_eq e]
    exact ((s.valid 0 (by decide)).transform u j).choose
      (((s.valid 1 (by decide)).transform u j).choose
        ((s.valid 2 (by decide)).transform u j))
  · rintro _ ⟨x,e,rfl⟩
    rw [Alarm.forward,get_make,level_eq (show bucket (act u x) < 3 from level_lt _)]
    have l := s.attains e u
    unfold get at l
    split_ifs at l
    · exact l.left _
    · exact (l.left _).right _
    · exact (l.right _).right _

def rules : Seg.Laws Atom Panel Tag where
  unit := neutral
  act := act
  chain := compose
  apply := forward
  join := join
  holds := Ranks
  seed := seed
  empty := singleton seed
  neutral := neutral_act
  compose := act_compose
  onMap := Ranks.forward
  onUnion := Ranks.join
  base := good_singleton _

end

end

end NR53.Alarm
