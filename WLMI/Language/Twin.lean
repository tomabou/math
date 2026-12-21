import WLMI.Language.Value

/-!
# Pairs of instantiations of a common program
The relation on the input and output types records the uses of scalars.
There is no condition on the scalar relation itself. In particular
the equations below do not assume that the two fields are isomorphic.
-/
noncomputable section
namespace WLMI.Twin
open Model

inductive Atomic {K L : Type} (S : Link K L) [Field K] [Field L]
    [DecidableEq K] [DecidableEq L] :
    {X X' Y Y' : Type} → Link X X' → Link Y Y' →
    {f : X → Y} → {g : X' → Y'} → Atom K f → Atom L g → Prop
  | copy {X X' : Type} {I : Link X X'} :
      Atomic S I I (@Atom.copy K _ _ X) (@Atom.copy L _ _ X')
  | fst {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} :
      Atomic S (pair I J) I (@Atom.fst K _ _ X Y) (@Atom.fst L _ _ X' Y')
  | snd {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} :
      Atomic S (pair I J) J (@Atom.snd K _ _ X Y) (@Atom.snd L _ _ X' Y')
  | nil {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} :
      Atomic S I (opt J) (@Atom.nil K _ _ X Y) (@Atom.nil L _ _ X' Y')
  | some {X X' : Type} {I : Link X X'} :
      Atomic S I (opt I) (@Atom.some K _ _ X) (@Atom.some L _ _ X')
  | left {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} :
      Atomic S I (sum I J) (@Atom.left K _ _ X Y) (@Atom.left L _ _ X' Y')
  | right {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} :
      Atomic S J (sum I J) (@Atom.right K _ _ X Y) (@Atom.right L _ _ X' Y')
  | emptyList {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} :
      Atomic S I (stack J) (@Atom.emptyList K _ _ X Y) (@Atom.emptyList L _ _ X' Y')
  | push {X X' : Type} {I : Link X X'} :
      Atomic S (pair I (stack I)) (stack I) (@Atom.push K _ _ X) (@Atom.push L _ _ X')
  | pop {X X' : Type} {I : Link X X'} :
      Atomic S (stack I) (opt (pair I (stack I))) (@Atom.pop K _ _ X) (@Atom.pop L _ _ X')
  | read {n : ℕ} {X X' : Type} {I : Link X X'} :
      Atomic S (pair (vec (Fin n) I) same) I (@Atom.read K _ _ n X) (@Atom.read L _ _ n X')
  | colors {n : ℕ} {X X' : Type} {I : Link X X'} :
      Atomic S (vec (Fin n) (pair I I)) (vec (Fin n × Bool) I) (@Atom.colors K _ _ n X) (@Atom.colors L _ _ n X')
  | entries {n : ℕ} {X X' : Type} {I : Link X X'} :
      Atomic S (vec (Fin n × Bool) I) (vec (Fin n) (pair I I)) (@Atom.entries K _ _ n X) (@Atom.entries L _ _ n X')
  | len {n : ℕ} {X X' : Type} {I : Link X X'} :
      Atomic S (vec (Fin n) I) same (@Atom.len K _ _ n X) (@Atom.len L _ _ n X')
  | feq {n : ℕ} :
      Atomic S (pair same same) same (@Atom.feq K _ _ n) (@Atom.feq L _ _ n)
  | fle {n : ℕ} :
      Atomic S (pair same same) same (@Atom.fle K _ _ n) (@Atom.fle L _ _ n)
  | val {n : ℕ} :
      Atomic S same same (@Atom.val K _ _ n) (@Atom.val L _ _ n)
  | index {n : ℕ} {X X' : Type} {I : Link X X'} (i : Fin n) :
      Atomic S I same (@Atom.index K _ _ n X i) (@Atom.index L _ _ n X' i)
  | inside (n : ℕ) :
      Atomic S same (opt same) (@Atom.inside K _ _ n) (@Atom.inside L _ _ n)
  | front {m : ℕ} {n : ℕ} :
      Atomic S same same (@Atom.front K _ _ m n) (@Atom.front L _ _ m n)
  | back {m : ℕ} {n : ℕ} :
      Atomic S same same (@Atom.back K _ _ m n) (@Atom.back L _ _ m n)
  | separate {m : ℕ} {n : ℕ} :
      Atomic S same (sum same same) (@Atom.separate K _ _ m n) (@Atom.separate L _ _ m n)
  | combine {m : ℕ} {n : ℕ} :
      Atomic S (pair same same) same (@Atom.combine K _ _ m n) (@Atom.combine L _ _ m n)
  | quotient {m : ℕ} {n : ℕ} :
      Atomic S same same (@Atom.quotient K _ _ m n) (@Atom.quotient L _ _ m n)
  | rem {m : ℕ} {n : ℕ} :
      Atomic S same same (@Atom.rem K _ _ m n) (@Atom.rem L _ _ m n)
  | nzero {X X' : Type} {I : Link X X'} :
      Atomic S I same (@Atom.nzero K _ _ X) (@Atom.nzero L _ _ X')
  | oneNat {X X' : Type} {I : Link X X'} :
      Atomic S I same (@Atom.oneNat K _ _ X) (@Atom.oneNat L _ _ X')
  | izero {X X' : Type} {I : Link X X'} :
      Atomic S I same (@Atom.izero K _ _ X) (@Atom.izero L _ _ X')
  | ionem {X X' : Type} {I : Link X X'} :
      Atomic S I same (@Atom.ionem K _ _ X) (@Atom.ionem L _ _ X')
  | zero {X X' : Type} {I : Link X X'} :
      Atomic S I same (@Atom.zero K _ _ X) (@Atom.zero L _ _ X')
  | one {X X' : Type} {I : Link X X'} :
      Atomic S I same (@Atom.one K _ _ X) (@Atom.one L _ _ X')
  | yes {X X' : Type} {I : Link X X'} :
      Atomic S I same (@Atom.yes K _ _ X) (@Atom.yes L _ _ X')
  | no {X X' : Type} {I : Link X X'} :
      Atomic S I same (@Atom.no K _ _ X) (@Atom.no L _ _ X')
  | nadd :
      Atomic S (pair same same) same (@Atom.nadd K _ _) (@Atom.nadd L _ _)
  | nmul :
      Atomic S (pair same same) same (@Atom.nmul K _ _) (@Atom.nmul L _ _)
  | ndiv :
      Atomic S (pair same same) same (@Atom.ndiv K _ _) (@Atom.ndiv L _ _)
  | nmod :
      Atomic S (pair same same) same (@Atom.nmod K _ _) (@Atom.nmod L _ _)
  | nsub :
      Atomic S (pair same same) same (@Atom.nsub K _ _) (@Atom.nsub L _ _)
  | neq :
      Atomic S (pair same same) same (@Atom.neq K _ _) (@Atom.neq L _ _)
  | nle :
      Atomic S (pair same same) same (@Atom.nle K _ _) (@Atom.nle L _ _)
  | iadd :
      Atomic S (pair same same) same (@Atom.iadd K _ _) (@Atom.iadd L _ _)
  | isub :
      Atomic S (pair same same) same (@Atom.isub K _ _) (@Atom.isub L _ _)
  | ile :
      Atomic S (pair same same) same (@Atom.ile K _ _) (@Atom.ile L _ _)
  | add :
      Atomic S (pair same same) same (@Atom.add K _ _) (@Atom.add L _ _)
  | sub :
      Atomic S (pair same same) same (@Atom.sub K _ _) (@Atom.sub L _ _)
  | rtimes :
      Atomic S (pair same same) same (@Atom.rtimes K _ _) (@Atom.rtimes L _ _)
  | le :
      Atomic S (pair same same) same (@Atom.le K _ _) (@Atom.le L _ _)
  | lt :
      Atomic S (pair same same) same (@Atom.lt K _ _) (@Atom.lt L _ _)
  | kzero {X X' : Type} {I : Link X X'} :
      Atomic S I S (@Atom.kzero K _ _ X) (@Atom.kzero L _ _ X')
  | kone {X X' : Type} {I : Link X X'} :
      Atomic S I S (@Atom.kone K _ _ X) (@Atom.kone L _ _ X')
  | kadd :
      Atomic S (pair S S) S (@Atom.kadd K _ _) (@Atom.kadd L _ _)
  | ksub :
      Atomic S (pair S S) S (@Atom.ksub K _ _) (@Atom.ksub L _ _)
  | kmul :
      Atomic S (pair S S) S (@Atom.kmul K _ _) (@Atom.kmul L _ _)
  | kinv :
      Atomic S S S (@Atom.kinv K _ _) (@Atom.kinv L _ _)
  | test :
      Atomic S S same (@Atom.test K _ _) (@Atom.test L _ _)
  | rinv :
      Atomic S same same (@Atom.rinv K _ _) (@Atom.rinv L _ _)
  | pack :
      Atomic S (pair same same) (pair same same) (@Atom.pack K _ _) (@Atom.pack L _ _)
  | unpack :
      Atomic S (pair same same) (pair same same) (@Atom.unpack K _ _) (@Atom.unpack L _ _)

inductive Program {K L : Type} (S : Link K L) [Field K] [Field L]
    [DecidableEq K] [DecidableEq L] :
    {X X' Y Y' : Type} → Link X X' → Link Y Y' → Cmd K X Y → Cmd L X' Y' → Prop
  | atom {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'}
      {f : X → Y} {g : X' → Y'} {c : Atom K f} {c' : Atom L g} (hc : Atomic S I J c c') :
      Program S I J (Cmd.atom c) (Cmd.atom c')
  | seq {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} {Z Z' : Type} {H : Link Z Z'}
      {c : Cmd K X Y} {c' : Cmd L X' Y'} (hc : Program S I J c c')
      {a : Cmd K Y Z} {a' : Cmd L Y' Z'} (ha : Program S J H a a') :
      Program S I H (Cmd.seq c a) (Cmd.seq c' a')
  | pair {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} {Z Z' : Type} {H : Link Z Z'}
      {c : Cmd K X Y} {c' : Cmd L X' Y'} (hc : Program S I J c c')
      {a : Cmd K X Z} {a' : Cmd L X' Z'} (ha : Program S I H a a') :
      Program S I (pair J H) (Cmd.pair c a) (Cmd.pair c' a')
  | branch {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'}
      {c : Cmd K X Bool} {c' : Cmd L X' Bool} (hc : Program S I same c c')
      {a : Cmd K X Y} {a' : Cmd L X' Y'} (ha : Program S I J a a')
      {b : Cmd K X Y} {b' : Cmd L X' Y'} (hb : Program S I J b b') :
      Program S I J (Cmd.branch c a b) (Cmd.branch c' a' b')
  | option {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} {Z Z' : Type} {H : Link Z Z'}
      {c : Cmd K X (Option Y)} {c' : Cmd L X' (Option Y')} (hc : Program S I (opt J) c c')
      {a : Cmd K X Z} {a' : Cmd L X' Z'} (ha : Program S I H a a')
      {b : Cmd K (Prod X Y) Z} {b' : Cmd L (Prod X' Y') Z'} (hb : Program S (pair I J) H b b') :
      Program S I H (Cmd.option c a b) (Cmd.option c' a' b')
  | sum {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} {Z Z' : Type} {H : Link Z Z'} {U U' : Type} {G : Link U U'}
      {c : Cmd K X (Sum Y Z)} {c' : Cmd L X' (Sum Y' Z')} (hc : Program S I (sum J H) c c')
      {a : Cmd K (Prod X Y) U} {a' : Cmd L (Prod X' Y') U'} (ha : Program S (pair I J) G a a')
      {b : Cmd K (Prod X Z) U} {b' : Cmd L (Prod X' Z') U'} (hb : Program S (pair I H) G b b') :
      Program S I G (Cmd.sum c a b) (Cmd.sum c' a' b')
  | table {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} (n : ℕ)
      {c : Cmd K (Prod X (Fin n)) Y} {c' : Cmd L (Prod X' (Fin n)) Y'} (hc : Program S (pair I same) J c c') :
      Program S I (vec (Fin n) J) (Cmd.table n c) (Cmd.table n c')
  | stream {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} {Z Z' : Type} {H : Link Z Z'} (n : ℕ)
      {c : Cmd K X Y} {c' : Cmd L X' Y'} (hc : Program S I J c c')
      {a : Cmd K (Prod X Y) (Prod Z Y)} {a' : Cmd L (Prod X' Y') (Prod Z' Y')} (ha : Program S (pair I J) (pair H J) a a') :
      Program S I (vec (Fin n) H) (Cmd.stream n c a) (Cmd.stream n c' a')
  | fold {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} (n : ℕ)
      {c : Cmd K X Y} {c' : Cmd L X' Y'} (hc : Program S I J c c')
      {a : Cmd K (Prod X (Prod (Fin n) Y)) Y} {a' : Cmd L (Prod X' (Prod (Fin n) Y')) Y'} (ha : Program S (pair I (pair same J)) J a a') :
      Program S I J (Cmd.fold n c a) (Cmd.fold n c' a')
  | unwind {X X' : Type} {I : Link X X'} {U U' : Type} {G : Link U U'} {Y Y' : Type} {J : Link Y Y'}
      {c : Cmd K X (List U)} {c' : Cmd L X' (List U')} (hc : Program S I (stack G) c c')
      {a : Cmd K X Y} {a' : Cmd L X' Y'} (ha : Program S I J a a')
      {b : Cmd K (Prod X (Prod U (Prod (List U) Y))) Y} {b' : Cmd L (Prod X' (Prod U' (Prod (List U') Y'))) Y'} (hb : Program S (pair I (pair G (pair (stack G) J))) J b b') :
      Program S I J (Cmd.unwind c a b) (Cmd.unwind c' a' b')
  | repeatUntil {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} {Z Z' : Type} {H : Link Z Z'} (n : ℕ)
      {c : Cmd K X Y} {c' : Cmd L X' Y'} (hc : Program S I J c c')
      {a : Cmd K (Prod X Y) (Sum Y Z)} {a' : Cmd L (Prod X' Y') (Sum Y' Z')} (ha : Program S (pair I J) (sum J H) a a') :
      Program S I (opt H) (Cmd.repeatUntil n c a) (Cmd.repeatUntil n c' a')
  | alarm {X X' : Type} {I : Link X X'} {Y Y' : Type} {J : Link Y Y'} (n : ℕ)
      {c : Cmd K X Y} {c' : Cmd L X' Y'} (hc : Program S I J c c') :
      Program S I (opt J) (Cmd.alarm n c) (Cmd.alarm n c')

end WLMI.Twin
