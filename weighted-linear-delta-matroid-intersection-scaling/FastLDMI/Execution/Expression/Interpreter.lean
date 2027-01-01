import FastLDMI.Execution.Expression.Records

/-! Runtime evaluation by recursion on the expression. A proof of equality contributes neither instructions nor data, and key comparisons ignore the supplied equality function. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

def runEntry {K A B : Type} [Field K] {f : A → B} (p : Expr K f) (x : A) : Evaluation B :=
  match p with
  | .atom a => entryOp a x
  | .pair a b => paired (runEntry a x) (runEntry b x)
  | .seq a b => compose (runEntry a x) (fun y => runEntry b y)
  | .save a b => keep x (runEntry a x) (fun y => runEntry b y)
  | .same _ k a b => entrySame k (runEntry a x) (runEntry b x)
  | .unpack => entryUnpack x
  | .branch a b c =>
    Evaluation.cond (runEntry a x) (fun _ => runEntry b x) (fun _ => runEntry c x)
  | .either a b c =>
    entryEither (runEntry a x) (fun i => runEntry b (x,i)) (fun i => runEntry c (x,i))
  | .table k a => entryTable k (fun i => runEntry a (x,i))
  | .sum a => entrySum (fun i => runEntry a (x,i))
  | .mask a => numberMask (fun i => runEntry a (x,i))
  | .tree a b c d e f g h =>
    entryTree (runEntry a x) (runEntry b x) (runEntry c x) (runEntry d x)
      (runEntry e x) (runEntry f x) (runEntry g x) (runEntry h x)
  | .initial a b c d =>
    entryInitial (runEntry a x) (runEntry b x) (runEntry c x) (runEntry d x)
  | .correct a _ => runEntry a x

end FastLDMI.Steps
