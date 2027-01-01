import FastLDMI.ReductionAudit.Erasure

/-! Recompile a closed LDMI program against a different scalar
implementation. The procedure code is not an input to the optimizer.
Changing the scalar implementation leaves the entire instruction tree
fixed, including literals, loops and the two branches of every test. -/

namespace FastLDMI.IntegralCode
open LDMI

variable {K W A B : Type} {o : Ops K W}

def op (u : Ops K W) {A B : Type} {f : A → B} (x : Atom o f) :
    Σ g : A → B, Atom u g :=
  match x with
  | .fzero => ⟨_,.fzero⟩
  | .fone => ⟨_,.fone⟩
  | .add => ⟨_,.add⟩
  | .sub => ⟨_,.sub⟩
  | .mul => ⟨_,.mul⟩
  | .isZero => ⟨_,.isZero⟩
  | .wzero => ⟨_,.wzero⟩
  | .plus => ⟨_,.plus⟩
  | .minus => ⟨_,.minus⟩
  | .half => ⟨_,.half⟩
  | .le => ⟨_,.le⟩
  | .lit b => ⟨_,.lit b⟩
  | .izero => ⟨_,.izero⟩
  | .next => ⟨_,.next⟩
  | .prev => ⟨_,.prev⟩
  | .ilt => ⟨_,.ilt⟩
  | .ieq => ⟨_,.ieq⟩
  | .imod2 => ⟨_,.imod2⟩
  | .first n => ⟨_,.first n⟩
  | .val => ⟨_,.val⟩
  | @Atom.eqIdx _ _ _ I e d => ⟨_,@Atom.eqIdx _ _ _ I e d⟩
  | @Atom.member _ _ _ I e d => ⟨_,@Atom.member _ _ _ I e d⟩
  | @Atom.view _ _ _ I e d => ⟨_,@Atom.view _ _ _ I e d⟩
  | .pack t => ⟨_,.pack t⟩
  | .unpack t => ⟨_,.unpack t⟩
  | .pairL => ⟨_,.pairL⟩
  | .pairR => ⟨_,.pairR⟩
  | .left => ⟨_,.left⟩
  | .right => ⟨_,.right⟩
  | .no => ⟨_,.no⟩
  | .yes => ⟨_,.yes⟩
  | .skip => ⟨_,.skip⟩
  | .read d => ⟨_,.read d⟩

def compile (u : Ops K W) {A B : Type} {f : A → B} (p : Code o f) :
    Σ g : A → B, Code u g :=
  match p with
  | .atom a => ⟨_,.atom (op u a).2⟩
  | .reciprocal => ⟨_,.reciprocal⟩
  | .pair a b => ⟨_,.pair (compile u a).2 (compile u b).2⟩
  | .seq a b => ⟨_,.seq (compile u a).2 (compile u b).2⟩
  | .cond c a b => ⟨_,.cond (compile u c).2 (compile u a).2 (compile u b).2⟩
  | .casesOpt c a b => ⟨_,.casesOpt (compile u c).2 (compile u a).2 (compile u b).2⟩
  | .casesSum c a b => ⟨_,.casesSum (compile u c).2 (compile u a).2 (compile u b).2⟩
  | .tab d k a => ⟨_,.tab d k (compile u a).2⟩
  | .scan d k s a b => ⟨_,.scan d k s (compile u a).2 (compile u b).2⟩

theorem op_control (u : Ops K W) {f : A → B} (x : Atom o f) :
    (op u x).2.control = x.control := by cases x <;> rfl

theorem control (u : Ops K W) {f : A → B} (p : Code o f) :
    (compile u p).2.control = p.control := by
  induction p <;> simp only [compile,Code.control,op_control, *]

end FastLDMI.IntegralCode
