import WLMI.Language.Twin
import WLMI.Random.JetFold

/-! # Untyped pseudocode, including the static integer parameters -/
noncomputable section
namespace WLMI.Twin
open Model

inductive Instruction
  | copy
  | fst
  | snd
  | nil
  | some
  | left
  | right
  | emptyList
  | push
  | pop
  | read (n : ℕ)
  | colors (n : ℕ)
  | entries (n : ℕ)
  | len (n : ℕ)
  | feq (n : ℕ)
  | fle (n : ℕ)
  | val (n : ℕ)
  | index (n : ℕ) (i : ℕ)
  | inside (n : ℕ)
  | front (m : ℕ) (n : ℕ)
  | back (m : ℕ) (n : ℕ)
  | separate (m : ℕ) (n : ℕ)
  | combine (m : ℕ) (n : ℕ)
  | quotient (m : ℕ) (n : ℕ)
  | rem (m : ℕ) (n : ℕ)
  | nzero
  | oneNat
  | izero
  | ionem
  | zero
  | one
  | yes
  | no
  | nadd
  | nmul
  | ndiv
  | nmod
  | nsub
  | neq
  | nle
  | iadd
  | isub
  | ile
  | add
  | sub
  | rtimes
  | le
  | lt
  | kzero
  | kone
  | kadd
  | ksub
  | kmul
  | kinv
  | test
  | rinv
  | pack
  | unpack

inductive Tree
  | atom (op : Instruction)
  | seq (c : Tree) (a : Tree)
  | pair (c : Tree) (a : Tree)
  | branch (c : Tree) (a : Tree) (b : Tree)
  | option (c : Tree) (a : Tree) (b : Tree)
  | sum (c : Tree) (a : Tree) (b : Tree)
  | table (n : ℕ) (c : Tree)
  | stream (n : ℕ) (c : Tree) (a : Tree)
  | fold (n : ℕ) (c : Tree) (a : Tree)
  | unwind (c : Tree) (a : Tree) (b : Tree)
  | repeatUntil (n : ℕ) (c : Tree) (a : Tree)
  | alarm (n : ℕ) (c : Tree)

variable {K L X X' Y Y' Ω Ω' : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
  {S : Link K L} {I : Link X X'} {J : Link Y Y'} {W : Link Ω Ω'}

def instruction : {X Y : Type} → {f : X → Y} → Atom K f → Instruction
  | _, _, _, @Atom.copy _ _ _ _ => .copy
  | _, _, _, @Atom.fst _ _ _ _ _ => .fst
  | _, _, _, @Atom.snd _ _ _ _ _ => .snd
  | _, _, _, @Atom.nil _ _ _ _ _ => .nil
  | _, _, _, @Atom.some _ _ _ _ => .some
  | _, _, _, @Atom.left _ _ _ _ _ => .left
  | _, _, _, @Atom.right _ _ _ _ _ => .right
  | _, _, _, @Atom.emptyList _ _ _ _ _ => .emptyList
  | _, _, _, @Atom.push _ _ _ _ => .push
  | _, _, _, @Atom.pop _ _ _ _ => .pop
  | _, _, _, @Atom.read _ _ _ n _ => .read n
  | _, _, _, @Atom.colors _ _ _ n _ => .colors n
  | _, _, _, @Atom.entries _ _ _ n _ => .entries n
  | _, _, _, @Atom.len _ _ _ n _ => .len n
  | _, _, _, @Atom.feq _ _ _ n => .feq n
  | _, _, _, @Atom.fle _ _ _ n => .fle n
  | _, _, _, @Atom.val _ _ _ n => .val n
  | _, _, _, @Atom.index _ _ _ n _ i => .index n i.val
  | _, _, _, @Atom.inside _ _ _ n => .inside n
  | _, _, _, @Atom.front _ _ _ m n => .front m n
  | _, _, _, @Atom.back _ _ _ m n => .back m n
  | _, _, _, @Atom.separate _ _ _ m n => .separate m n
  | _, _, _, @Atom.combine _ _ _ m n => .combine m n
  | _, _, _, @Atom.quotient _ _ _ m n => .quotient m n
  | _, _, _, @Atom.rem _ _ _ m n => .rem m n
  | _, _, _, @Atom.nzero _ _ _ _ => .nzero
  | _, _, _, @Atom.oneNat _ _ _ _ => .oneNat
  | _, _, _, @Atom.izero _ _ _ _ => .izero
  | _, _, _, @Atom.ionem _ _ _ _ => .ionem
  | _, _, _, @Atom.zero _ _ _ _ => .zero
  | _, _, _, @Atom.one _ _ _ _ => .one
  | _, _, _, @Atom.yes _ _ _ _ => .yes
  | _, _, _, @Atom.no _ _ _ _ => .no
  | _, _, _, @Atom.nadd _ _ _ => .nadd
  | _, _, _, @Atom.nmul _ _ _ => .nmul
  | _, _, _, @Atom.ndiv _ _ _ => .ndiv
  | _, _, _, @Atom.nmod _ _ _ => .nmod
  | _, _, _, @Atom.nsub _ _ _ => .nsub
  | _, _, _, @Atom.neq _ _ _ => .neq
  | _, _, _, @Atom.nle _ _ _ => .nle
  | _, _, _, @Atom.iadd _ _ _ => .iadd
  | _, _, _, @Atom.isub _ _ _ => .isub
  | _, _, _, @Atom.ile _ _ _ => .ile
  | _, _, _, @Atom.add _ _ _ => .add
  | _, _, _, @Atom.sub _ _ _ => .sub
  | _, _, _, @Atom.rtimes _ _ _ => .rtimes
  | _, _, _, @Atom.le _ _ _ => .le
  | _, _, _, @Atom.lt _ _ _ => .lt
  | _, _, _, @Atom.kzero _ _ _ _ => .kzero
  | _, _, _, @Atom.kone _ _ _ _ => .kone
  | _, _, _, @Atom.kadd _ _ _ => .kadd
  | _, _, _, @Atom.ksub _ _ _ => .ksub
  | _, _, _, @Atom.kmul _ _ _ => .kmul
  | _, _, _, @Atom.kinv _ _ _ => .kinv
  | _, _, _, @Atom.test _ _ _ => .test
  | _, _, _, @Atom.rinv _ _ _ => .rinv
  | _, _, _, @Atom.pack _ _ _ => .pack
  | _, _, _, @Atom.unpack _ _ _ => .unpack

def tree : {X Y : Type} → Cmd K X Y → Tree
  | _, _, .atom c => .atom (instruction c)
  | _, _, .seq c a => .seq (tree c) (tree a)
  | _, _, .pair c a => .pair (tree c) (tree a)
  | _, _, .branch c a b => .branch (tree c) (tree a) (tree b)
  | _, _, .option c a b => .option (tree c) (tree a) (tree b)
  | _, _, .sum c a b => .sum (tree c) (tree a) (tree b)
  | _, _, .table n c => .table n (tree c)
  | _, _, .stream n c a => .stream n (tree c) (tree a)
  | _, _, .fold n c a => .fold n (tree c) (tree a)
  | _, _, .unwind c a b => .unwind (tree c) (tree a) (tree b)
  | _, _, .repeatUntil n c a => .repeatUntil n (tree c) (tree a)
  | _, _, .alarm n c => .alarm n (tree c)

theorem Atomic.same {f : X → Y} {g : X' → Y'} {a : Atom K f} {b : Atom L g}
    (h : Atomic S I J a b) : instruction a = instruction b := by
  cases h <;> rfl

theorem Program.same {c : Cmd K X Y} {d : Cmd L X' Y'} (h : Program S I J c d) :
    tree c = tree d := by
  induction h with
  | atom ha => simp only [tree,ha.same]
  | _ => simp_all only [tree]

inductive Draw
  | empty
  | fair
  | pair (a b : Draw)
  | array (n : ℕ) (a : Draw)

def draw : {Ω : Type} → LV.Source Ω → Draw
  | _, .empty => .empty
  | _, .fair => .fair
  | _, .pair a b => .pair (draw a) (draw b)
  | _, .array n a => .array n (draw a)

inductive Tapes : {Ω Ω' : Type} → Link Ω Ω' → LV.Source Ω → LV.Source Ω' → Prop
  | empty : Tapes same .empty .empty
  | fair : Tapes same .fair .fair
  | pair {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'}
      {a : LV.Source X} {a' : LV.Source X'} (ha : Tapes I a a')
      {b : LV.Source Y} {b' : LV.Source Y'} (hb : Tapes J b b') :
      Tapes (pair I J) (.pair a b) (.pair a' b')
  | array {X X' : Type} {I : Link X X'} (n : ℕ)
      {a : LV.Source X} {a' : LV.Source X'} (ha : Tapes I a a') :
      Tapes (vec (Fin n) I) (.array n a) (.array n a')

variable {a : LV.Source Ω} {b : LV.Source Ω'}

theorem Tapes.same (h : Tapes W a b) : draw a = draw b := by
  induction h <;> simp_all only [draw]

theorem Tapes.matching (h : Tapes W a b) : ∃ e : Ω ≃ Ω', ∀ w, W w (e w) := by
  induction h with
  | empty | fair => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | pair _ _ ih jh =>
    obtain ⟨e,h⟩ := ih
    obtain ⟨f,g⟩ := jh
    exact ⟨Equiv.prodCongr e f, fun _ => ⟨h _,g _⟩⟩
  | array _ _ ih =>
    obtain ⟨e,h⟩ := ih
    exact ⟨Equiv.arrowCongr (Equiv.refl _) e, fun _ _ => h _⟩

def Plan (S : Link K L) (I : Link X X') (J : Link Y Y') (W : Link Ω Ω')
    (p : LV.Program K X Y Ω) (q : LV.Program L X' Y' Ω') :=
  Tapes W p.coins q.coins ∧ Program S (pair I W) J p.code q.code

def Joint (S : Link K L) (I : Link X X') (J : Link Y Y')
    (p : LV.Jet K X Y) (q : LV.Jet L X' Y') :=
  ∃ W : Link p.Space q.Space, Tapes W p.tape q.tape ∧ Program S (pair I W) J p.body q.body

def code (p : LV.Program K X Y Ω) := (draw p.coins,tree p.code)

namespace Joint
variable {p : LV.Jet K X Y} {q : LV.Jet L X' Y'}

def rel (h : Joint S I J p q) := h.choose

theorem tape (h : Joint S I J p q) : Tapes h.rel p.tape q.tape := h.choose_spec.1
theorem body (h : Joint S I J p q) : Program S (pair I h.rel) J p.body q.body := h.choose_spec.2

end Joint
end WLMI.Twin
