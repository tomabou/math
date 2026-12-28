import GMP.Audit.Search
import GMP.Time.Search.MiniPick
import GMP.Execution.GuardTerms

/-!
# Two paid lookups for a Boolean product and a witness

The input relations are row numbers at the local scale of the ordered
search. Preparation of the three tables is accounted for separately.
This file instantiates the scalar evaluator and its guarded translation.
-/

namespace GMP.Search.Lookup

open GMP.Execution GMP.Queries.Digit Mini
open ScalarTrace (Format)

abbrev View := ReadView Bit
abbrev Expr := ScalarTerm Bit

private def lane : Format Bit false Lane := .pair .index (.pair .index .index)
private def block : Format Bit false Block := .pair lane (.pair lane lane)
private def format : Format Bit false Sheet := .pair block (.pair block block)

def fetch : Expr Request Sheet :=
  .bind
    (.bind (.idx .mul (.snd (.fst (.fst .arg))) (.fst (.snd .arg)))
      (.idx .add (.snd .arg) (.snd (.snd (.fst .arg)))))
    (.read format (.snd (.fst (.fst .arg))) (.snd .arg) (.lit format Mini.none))

def lookupEvents : List Event :=
  [.arithmetic,.assign,.arithmetic,.assign] ++ List.replicate 27 .load

def checkedEvents : List Event :=
  [.arithmetic,.assign,.arithmetic,.assign,.load,.assign,.compare,.guard] ++
    List.replicate 27 .load

theorem lookup (x : Request) :
    erase (fetch.base.eval x) = Mini.inspect x ∧
    fetch.eval x = ((Mini.inspect x).1,lookupEvents) := ⟨rfl,rfl⟩

variable {k a b : ℕ} {t : Kit} {R S : Rel}

theorem inRange (v : Audit.Covers k t) (p : a < limit k) (q : b < limit k) :
    fetch.protect.eval (t,a,b) = ((Mini.inspect (t,a,b)).1,checkedEvents) := by
  have hit := (Audit.inspect v p q).1
  change cell t.1.2 a b < t.2.size at hit
  unfold cell at hit
  simp only [fetch,ScalarTerm.protect,ScalarTerm.guardIndex,ScalarTerm.guardRead,
    ScalarTerm.eval,ReadView.run,Index.run,op,choose,Execution.join,hit,decide_true,ite_true,
    Format.access_eq]
  rfl

def product : Expr Request ℕ :=
  .bind fetch (.value .index (.fst (.snd (.fst (.fst (.snd (.snd .arg)))))))

theorem product_eq (x : Request) :
    erase (product.base.eval x) = Mini.times x ∧
    product.eval x = ((Mini.times x).1,lookupEvents ++ [.assign]) := ⟨rfl,rfl⟩

private def symbol : View ((Kit × ℕ) × Sheet) ℕ :=
  .snd (.snd (.fst (.fst (.snd .arg))))

def divide : Expr (ℕ × ℕ) (ℕ × ℕ) :=
  .bind (.idx .div (.snd .arg) (.fst .arg))
    (.bind (.idx .mod (.snd (.fst .arg)) (.fst (.fst .arg)))
      (.value (.pair .index .index) (.pair (.snd (.fst .arg)) (.snd .arg))))

def select : Expr (Kit × ℕ) Choice :=
  .bind (.input (.pair (.fst .arg) (.pair (.snd .arg) (.snd .arg))) fetch)
    (.bind (.idx .sub symbol (.lit .index 1))
      (.bind (.input (.pair (.fst (.fst (.fst (.fst (.fst .arg))))) (.snd .arg)) divide)
        (.bind (.idx .lt (.lit .index 0) (.comp (.fst (.fst .arg)) symbol))
          (.value (.pair .bit (.pair .index .index)) (.pair (.snd .arg) (.snd (.fst .arg)))))))

def pickEvents : List Event :=
  lookupEvents ++ [.assign,.arithmetic,.assign,.arithmetic,.assign,.arithmetic,.assign,
    .assign,.compare,.assign]

theorem select_eq (x : Kit × ℕ) :
    erase (select.base.eval x) = Mini.pick x ∧
    select.eval x = ((Mini.pick x).1,pickEvents) := ⟨rfl,rfl⟩

theorem product_checked (v : Audit.Covers k t) (p : a < limit k) (q : b < limit k) :
    product.protect.eval (t,a,b) =
      ((Mini.times (t,a,b)).1,checkedEvents ++ [.assign]) := by
  simp only [product,ScalarTerm.protect,ScalarTerm.eval,inRange v p q]
  rfl

private def splitEvents : List Event :=
  [.compare,.guard,.arithmetic,.assign,.compare,.guard,.arithmetic,.assign]

theorem divide_checked (pos : 0 < k) (j : ℕ) :
    divide.protect.eval (k,j) = ((j/k,j%k),splitEvents) := by
  simp only [divide,ScalarTerm.protect,ScalarTerm.guardIndex,ScalarTerm.eval,
    ReadView.run,Index.run,op,choose,Execution.join,Nat.ne_of_gt pos,decide_false,
    Bool.false_eq_true,ite_false]
  rfl

def selectedEvents : List Event :=
  checkedEvents ++ [.assign,.arithmetic,.assign] ++ splitEvents ++ [.assign,.compare,.assign]

theorem select_checked (v : Audit.Covers k t) (pos : 0 < k) (p : a < limit k) :
    select.protect.eval (t,a) = ((Mini.pick (t,a)).1,selectedEvents) := by
  have pos' : 0 < t.1.1 := v.2.1.rows.symm ▸ pos
  simp only [select,ScalarTerm.protect,ScalarTerm.guardIndex,ScalarTerm.eval,
    ReadView.run,Index.run,op,inRange v p p,divide_checked pos']
  rfl

def firstPair : Expr Request Choice :=
  .bind product (.input (.pair (.fst (.fst .arg)) (.snd .arg)) select)

def pairEvents := lookupEvents ++ [.assign,.assign] ++ pickEvents
def checkedPair := checkedEvents ++ [.assign,.assign] ++ selectedEvents

theorem firstPair_eq (x : Request) :
    firstPair.eval x = ((Mini.pick (x.1,(Mini.times x).1)).1,pairEvents) := by
  simp only [firstPair,ScalarTerm.eval,ReadView.run,(product_eq x).2,Execution.join]
  rw [(select_eq _).2]
  rfl

theorem firstPair_checked (v : Audit.Covers k t) (pos : 0 < k)
    (p : Represents k a R) (q : Represents k b S) :
    firstPair.protect.eval (t,a,b) =
      ((Mini.pick (t,(Mini.times (t,a,b)).1)).1,checkedPair) := by
  have hit := (v.2.1.times p q).small
  simp only [firstPair,ScalarTerm.protect,ScalarTerm.eval,ReadView.run,
    product_checked v p.small q.small,Execution.join,select_checked v pos hit]
  rfl

/-- One execution of the guarded expression and the unguarded one return
the same witness or negative certificate, even when the product is empty. -/
theorem witness (v : Audit.Covers k t) (pos : 0 < k)
    (p : Represents k a R) (q : Represents k b S) :
    ∃ o, Picks k (chain k R S) o ∧
      firstPair.eval (t,a,b) = (o,pairEvents) ∧
      firstPair.protect.Defined (t,a,b) ∧
      firstPair.protect.eval (t,a,b) = (o,checkedPair) ∧
      pairEvents.length = 74 ∧ pairEvents.count .load = 54 ∧
      checkedPair.length = 86 ∧ checkedPair.count .load = 56 :=
  ⟨_,v.2.1.pick (v.2.1.times p q),firstPair_eq _,(firstPair.protect_spec _).1,
    firstPair_checked v pos p q,rfl,by decide,rfl,by decide⟩

end GMP.Search.Lookup

