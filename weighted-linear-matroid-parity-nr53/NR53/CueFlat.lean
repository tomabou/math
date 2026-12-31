import NR53.CueAction
import NR53.SealKeys

/-! A record uses one source and at most one secondary coordinate. Test the two stamps and keep the earlier positive one. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Cue
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}

def bent (a : Strip F) (i : ℕ) :=
  !(decide ((a.2.2 i).2 = 0)) && !(decide ((a.2.2 i).1 = i))
def earlier (p : Mem ℕ) (i j u v : ℕ) :=
  if decide (0 < v) && decide (v < u) then (v,p j) else (u,p i)

def dataAt (a : Strip F) (b : MapData F) (i u v : ℕ) : Item :=
  let j := (a.2.2 i).1
  ((bent a i && !oldAt b i,i),(bent a i && oldAt b j,j),decide (0 < v),
    earlier a.1.2.2.1 i j u v)

def read (a : Strip F) (b : MapData F) (i : ℕ) :=
  dataAt a b i (whenOn a i) (whenOn a (a.2.2 i).1)

abbrev Source (F : Type) := Strip F × MapData F × ℕ × Ids
def collect (x : Source F) := fold x.2.2.1 x.2.2.2 (read x.1 x.2.1) x.2.2.2.1

theorem grants_iff (a : Strip F) (b : MapData F) :
    Grants (read a b i) j ↔ bent a i = true ∧ oldAt b j = true ∧ (a.2.2 i).1 = j := by
  simp only [read,dataAt,Grants,give,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h,t⟩,rfl⟩;exact ⟨h,t,rfl⟩
  rintro ⟨h,t,rfl⟩;exact ⟨⟨h,t⟩,rfl⟩

theorem retires_iff (a : Strip F) (b : MapData F) :
    Retires (read a b i) j ↔
      (bent a i = true ∧ oldAt b i ≠ true ∧ i = j) ∨
      (Grants (read a b i) j ∧ 0 < whenOn a j) := by
  have y (g : Grants (read a b i) j) := ((grants_iff a b).mp g).2.2
  rw [Retires]
  apply or_congr
  · simp only [read,dataAt,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,and_assoc]
  exact and_congr_right fun e => by simp only [read,dataAt,y e,decide_eq_true_eq]

theorem point_read (a : Strip F) (b : MapData F) (h : Grants (read a b i) j) :
    point (read a b i) =
      earlier a.1.2.2.1 i j (whenOn a i) (whenOn a j) := by
  rw [← ((grants_iff a b).mp h).2.2]
  rfl

/-! The only fields read besides the two order queries are local scalar fields. Queue operations and every conditional write are explicit. -/
theorem fixed_emit {v : X → Bool × ℕ} {z : X → Ids} (a : Fixed F v) (b : Fixed F z) :
    Fixed F (fun i => emit (v i) (z i)) :=
  a.fst.branch ((b.fst.inc (.num 1)).pair (b.snd.put b.fst a.snd)) b

theorem fixed_add {v : X → Item} {z : X → Pool} (a : Fixed F v) (b : Fixed F z) :
    Fixed F (fun i => add (v i) (z i)) := by
  have y := a.snd.fst
  have r := a.snd.snd.snd
  have w := b.snd.snd
  have l := (y.fst.both (r.fst.lt (w.fst.get y.snd))).branch
    ((w.fst.put y.snd r.fst).pair (w.snd.put y.snd r.snd)) w
  exact (fixed_emit ((y.fst.both a.snd.snd.fst).pair y.snd) (fixed_emit a.fst b.fst)).pair
    ((fixed_emit y b.snd.fst).pair l)

theorem fixed_empty {a : X → ℕ} (v : Fixed F a) : Fixed F (fun x => empty (a x)) :=
  let z := Fixed.num (F:=F) (X:=X) 0
  let d := z.pair z.empty
  d.pair (d.pair ((v.inc (.num 2)).empty.pair z.empty))

end NR53.Reserve.Cue
