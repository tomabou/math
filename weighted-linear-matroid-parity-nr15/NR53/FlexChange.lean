import NR53.SweepBoth

/-! A shear of an ordinary pair is composed as a two-by-two matrix. This gives exactly the same explicit change as a one-axis shear, even after repeated reversals of the two roles. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}

def localWord (t : ℕ) (b : Bool) (i r : ℕ) (v : F) :=
  word t 2 b false i r 0 ((1,v),0,1) (fun _ => false)

def choose (t : ℕ) (b : Bool) (i : ℕ) (x : ℕ × F) (g : Bool) :=
  if g then instr t b i x else if x.2 = 0 then idleAt F t b else localWord t b i x.1 x.2

theorem fixed_local {t i r : X → ℕ} {b : X → Bool} {v : X → F}
    (f : Fixed F t) (l : Fixed F b) (a : Fixed F i) (e : Fixed F r) (d : Fixed F v) :
    Fixed F (fun x => localWord (t x) (b x) (i x) (r x) (v x)) :=
  fixed_word f (.num 2) l (.bit false) a e (.lit 0)
    (((Fixed.lit 1).pair d).pair ((Fixed.lit 0).pair (.lit 1))) (Fixed.bit false).empty

theorem fixed_choose {t i : X → ℕ} {b g : X → Bool} {v : X → ℕ × F}
    (f : Fixed F t) (l : Fixed F b) (a : Fixed F i) (d : Fixed F v) (p : Fixed F g) :
    Fixed F (fun x => choose (t x) (b x) (i x) (v x) (g x)) :=
  p.branch (fixed_instr f l a d)
    (Fixed.by_test d.snd.isZero (fixed_plain f (.num 4) l (.num 0) (.num 0) (.lit 0))
      (fixed_local f l a d.fst d.snd))

theorem rotate_eq :
    rotated B i r ((1,v),0,1) = sheared B i r v := by
  funext k l
  by_cases h : k = i
  · simp [rotated,sheared,h]
  by_cases g : k = r
  · simpa only [rotated,sheared,ite_eq_right h,ite_eq_left g,zero_mul,one_mul,zero_add]
      using congrArg (fun j => B j l) g.symm
  simp [rotated,sheared,h,g]

theorem change_eq (x : ℕ × F) :
    explicit B (choose t b i x o) = explicit B (instr t b i x) := by
  cases o
  · by_cases a : x.2 = 0
    · simp [choose,instr,a]
    simp only [choose,ite_eq_right Bool.false_ne_true,instr,ite_eq_right a]
    change atDir (rotated (atDir B b) i x.1 ((1,x.2),0,1)) b =
      atDir (sheared (atDir B b) i x.1 x.2) b
    rw [rotate_eq]
  · rfl

theorem local_update :
    update z (localWord t b i r v) = rotate z b i r ((1,v),0,1) := rfl

theorem local_admit (e : i < width z b) (l : r < width z b) (q : i ≠ r)
    (a : WithinPair i r (side z b i)) (f : WithinPair i r (side z b r)) :
    Admits z (localWord t b i r v) :=
  ⟨by simp [localWord,word,tag],by simp [localWord,word,tag],fun _ _ => e,fun _ _ => l,
    fun _ => q,fun _ => a,fun _ => f,by simp [localWord,word,tag],
    by simp [localWord,word,tag],by simp [localWord,word,tag]⟩

theorem choose_type (x : ℕ × F) :
    time (choose t b i x o) = t ∧ 2 ≤ tag (choose t b i x o) := by
  unfold choose instr
  split_ifs <;> constructor <;> first | rfl | simp [idleAt,plain,word,tag]

/-! Every instruction has constant access cost given the class size flags. Substituting pair compositions does not change even the transient explicit matrices. -/
section

def single (t : ℕ) (b : Bool) (d : Offset F) (g : Mem Bool) : Tape F :=
  fun i => choose t b i (d i) (g i)

def two (t m : ℕ) (d : Offset F) (g : Mem Bool) :=
  stitch (single t true d g) m (single t false d g)

theorem single_eq :
    values (single t b d g) B k = values (linePass t b d) B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [values_step,values_step,ih]
    exact change_eq _

theorem two_eq :
    values (two t m d g) B k = values (both t m d) B k := by
  by_cases e : k ≤ m
  · rw [two,both,first_values e,first_values e,single_eq]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt (not_le.mp e))
  rw [two,both,second_values,second_values,single_eq,single_eq]

theorem two_type :
    time (two t m d g i) = t ∧ 2 ≤ tag (two t m d g i) := by
  unfold two stitch single
  split <;> exact choose_type _

theorem fixed_two {t m i : X → ℕ} {d : X → Offset F} {g : X → Mem Bool}
    (a : Fixed F t) (l : Fixed F m) (c : Fixed F i)
    (f : Fixed F (fun x : X × ℕ => d x.1 x.2)) (u : Fixed F g) :
    Fixed F (fun x => two (t x) (m x) (d x) (g x) (i x)) := by
  have v := Fixed.var (F:=F) (X:=X)
  have h := c.dec l
  exact Fixed.by_test (c.lt l) (fixed_choose a (.bit true) c ((v.pair c).seq f) (u.get c))
    (fixed_choose a (.bit false) h ((v.pair h).seq f) (u.get h))

variable {Q S : Tape F}

end

end NR53.Held.Online.Flex
