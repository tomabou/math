import LDMI.Machine

/-!
## 入力寸法から独立なプログラム
型と証明、実行時に入る寸法の値を消去しても命令、真偽値のリテラル、
両方の分岐、各ループの長さの式と添字のタグ構成は残す。
ループ本体の中でも、すべてのタグ付き区間に同じ三つの寸法を使う。
-/
namespace LDMI

inductive Segments where
  | fin (e : Coefficients)
  | sum (a b : Segments)

def Axis.segments {I : Type} (d : Axis I) : Segments :=
  match d with
  | .fin _ e => .fin e
  | .sum a b => .sum a.segments b.segments

inductive Control where
  | fzero | fone | add | sub | mul | isZero | reciprocal
  | wzero | plus | minus | half | le
  | lit (b : Bool)
  | izero | next | prev | ilt | ieq | imod2 | first | val | eqIdx
  | member | view | pack | unpack | pairL | pairR | left | right | no | yes | skip | read
  | pair (a b : Control)
  | seq (a b : Control)
  | cond (c a b : Control)
  | casesOpt (c a b : Control)
  | casesSum (c a b : Control)
  | tab (tags : Segments) (length : Coefficients) (body : Control)
  | scan (tags : Segments) (length : Coefficients) (init body : Control)

variable {K W : Type} {o : Ops K W}

def Atom.control {A B : Type} {f : A → B} (a : Atom o f) : Control :=
  match a with
  | .fzero => .fzero
  | .fone => .fone
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .isZero => .isZero
  | .wzero => .wzero
  | .plus => .plus
  | .minus => .minus
  | .half => .half
  | .le => .le
  | .lit b => .lit b
  | .izero => .izero
  | .next => .next
  | .prev => .prev
  | .ilt => .ilt
  | .ieq => .ieq
  | .imod2 => .imod2
  | .first _ => .first
  | .val => .val
  | @Atom.eqIdx _ _ _ _ _ _ => .eqIdx
  | @Atom.member _ _ _ _ _ _ => .member
  | @Atom.view _ _ _ _ _ _ => .view
  | .pack _ => .pack
  | .unpack _ => .unpack
  | .pairL => .pairL
  | .pairR => .pairR
  | .left => .left
  | .right => .right
  | .no => .no
  | .yes => .yes
  | .skip => .skip
  | .read _ => .read

def Code.control {A B : Type} {f : A → B} (p : Code o f) : Control :=
  match p with
  | .atom a => a.control
  | .reciprocal => .reciprocal
  | .pair u v => .pair u.control v.control
  | .seq u v => .seq u.control v.control
  | .cond c u v => .cond c.control u.control v.control
  | .casesOpt c u v => .casesOpt c.control u.control v.control
  | .casesSum c u v => .casesSum c.control u.control v.control
  | .tab d k u => .tab d.segments k.size.expr u.control
  | .scan d k _ u v => .scan d.segments k.size.expr u.control v.control

end LDMI
