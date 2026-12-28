import GMP.Execution.Physical
import GMP.Execution.Domains
import GMP.Constants.Syntax
import GMP.Structures.RawProof

/-!
# Offsets in a sparse store with unit literals

The only literals used by the following direct programs are 0 and 1.
Triple an index by two additions. To reach the last field add 1 twice.
A rejected candidate slot is replaced by 0 before any address arithmetic.
-/

namespace GMP.Execution.Bounded

open GMP.Cost GMP.Structures.Raw ScalarTrace

variable {F X : Type}

def triple (v : ReadView F X ℕ) : ScalarTerm F X ℕ :=
  .input v (.bind (.idx .add .arg .arg) (.idx .add (.snd .arg) (.fst .arg)))

def twoMore (v : ReadView F X ℕ) : ScalarTerm F X ℕ :=
  .bind (.idx .add v (.lit .index 1)) (.idx .add (.snd .arg) (.lit .index 1))

/-- The guarded candidate is selected before computing its address. -/
def index (F : Type) : ScalarTerm F (ℕ × Bool) ℕ :=
  .bind (.branch (.value .bit (.snd .arg)) (.value .index (.fst .arg))
    (.value .index (.lit .index 0))) (triple (.snd .arg))

def header (F : Type) : Code F (ℕ × ℕ) (ℕ × Table.Descriptor) :=
  .observe <|
  .bind (triple (.snd .arg)) <|
  .bind (.value .index (.fst (.fst .arg))) <|
  .bind (.idx .add (.snd .arg) (.snd (.fst .arg))) <|
  .bind (.value .index (.lit .index 0)) <|
  .value (.pair .index (Table.descriptor F))
    (.pair (.snd (.fst .arg)) (.pair (.snd (.fst (.fst .arg)))
      (.pair (.snd (.fst (.fst (.fst (.fst .arg))))) (.snd .arg))))

variable [Field F] [DecidableEq F]

theorem triple_run (v : ReadView F X ℕ) (x : X) :
    (triple v).eval x = (3*v.run x,[.arithmetic,.assign,.arithmetic]) := by
  change (v.run x+v.run x+v.run x,_) = _
  rw [show v.run x+v.run x+v.run x = 3*v.run x by omega]
  rfl

theorem more_run (v : ReadView F X ℕ) (x : X) :
    (twoMore v).eval x = (v.run x+2,[.arithmetic,.assign,.arithmetic]) := rfl

theorem index_run (F : Type) [Field F] [DecidableEq F] (j : ℕ) (b : Bool) :
    (index F).eval (j,b) =
      (3*(if b then j else 0),[.guard,.assign,.arithmetic,.assign,.arithmetic]) := by
  cases b <;> simp only [index,ScalarTerm.eval,triple_run,join,choose,pureVal,ReadView.run]
  all_goals rfl

theorem triple_domain (v : ReadView F X ℕ) (x : X) : (triple v).Defined x :=
  ⟨trivial,trivial⟩

theorem more_domain (v : ReadView F X ℕ) (x : X) : (twoMore v).Defined x :=
  ⟨trivial,trivial⟩

theorem index_domain (F : Type) [Field F] [DecidableEq F] (j : ℕ) (b : Bool) :
    (index F).Defined (j,b) := by
  cases b <;> exact ⟨⟨trivial,trivial⟩,triple_domain _ _⟩

theorem header_domain (base n : ℕ) : (header F).Defined (base,n) :=
  ⟨triple_domain _ _,trivial,trivial,trivial,trivial⟩

theorem header_run (base n : ℕ) :
    (header F).eval (base,n) =
      ((base + 3*n,base,n,0),[.arithmetic,.assign,.arithmetic,.assign,
        .assign,.arithmetic,.assign,.assign]) := by
  simp only [header,Code.eval,ScalarTerm.eval,triple_run,join,ReadView.run,pureVal,Index.run,op]
  rfl

end GMP.Execution.Bounded
