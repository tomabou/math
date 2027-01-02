import NR53.HIStay
import NR53.TapeCost
import NR53.HINames
import UMP.HIReverseInput

/-! The lower scan uses chosen pairs first. Its order and the root
order are computed by scans in the original coordinates. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {a : Roster} {i : ℕ}

def addPair (z : Ids) (i : ℕ) := Tape.push (Tape.push z (2*i)) (2*i+1)
def addSingle (p : ℕ) (z : Ids) (i : ℕ) := Tape.push z (2*p+i)
def gatherNames (z : Ids) (add : Ids → ℕ → Ids) (b : Mem Bool) (n : ℕ) :=
  scan z (fun i w => if b i then add w i else w) n
def inputTape (p : ℕ) (b : Mem Bool) :=
  gatherNames (gatherNames Tape.nil addPair b p) addPair (fun i => !b i) p
def rootTape (r p : ℕ) (b : Mem Bool) :=
  gatherNames Tape.nil (addSingle p) b r

theorem order_range (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem index_scan {X : Type} (z : X) (g : ℕ → X → X) (n : ℕ) :
    scan z g n = (List.range n).foldl (fun a i => g i a) z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan,ih,List.range_succ,List.foldl_append];rfl

theorem gathering {V : Type} {n : ℕ} (e : V → ℕ) (l : List V)
    (f : Fin n → List V) (b : Mem Bool) (a : Fin n → Bool)
    (add : Ids → ℕ → Ids) (eq : ∀ i : Fin n, b i.val = a i)
    (put : ∀ (l : List V) (i : Fin n), add (Tape.raw e l) i.val = Tape.raw e (l ++ f i)) :
    gatherNames (Tape.raw e l) add b n =
      Tape.raw e (l ++ ((List.finRange n).filter a).flatMap f) := by
  rw [gatherNames,index_scan,← order_range,List.foldl_map]
  generalize List.finRange n = t
  induction t generalizing l with
  | nil => simp
  | cons i t ih =>
    rw [List.foldl_cons,eq]
    cases h : a i
    · simpa [h] using ih l
    · rw [ite_eq_left rfl,put,ih]
      simp [h]

theorem input_order {b : Mem Bool} (mem : ∀ i : Fin p, b i.val = true ↔ i ∈ J) :
    inputTape p b = Tape.raw ident (cfg J S N).input := by
  let f := fun i : Fin p => ([.inl (i,false),.inl (i,true)] : List (Vertex p r (N+1)))
  have put : ∀ l (i : Fin p), addPair (Tape.raw ident l) i.val = Tape.raw ident (l ++ f i) := by
    intro l i
    let x := fun b => (Sum.inl (i,b) : Vertex p r (N+1))
    change Tape.push (Tape.push (Tape.raw ident l) (ident (x false))) (ident (x true)) = _
    rw [Tape.push_raw,Tape.push_raw,List.append_assoc]
    rfl
  have step : gatherNames Tape.nil addPair b p =
      Tape.raw ident ((UMP.Candidates.labels J).flatMap f) := by
    simpa only [Tape.raw_nil,List.nil_append] using!
      gathering ident [] f b (fun i => decide (i ∈ J)) addPair
        (fun i => Bool.eq_iff_iff.mpr (by simp [mem])) put
  rw [inputTape,step]
  change _ = Tape.raw ident ((UMP.Candidates.labels J ++ UMP.Candidates.labels Jᶜ).flatMap f)
  rw [List.flatMap_append]
  exact gathering ident _ f _ (fun i => decide (i ∈ Jᶜ)) addPair
    (fun i => Bool.eq_iff_iff.mpr (by simp [← mem])) put

theorem root_order {b : Mem Bool} (mem : ∀ i : Fin r, b i.val = true ↔ i ∈ S) :
    rootTape r p b = Tape.raw ident (cfg J S N).roots := by
  let f := fun i : Fin r => ([.inr (.inl i)] : List (Vertex p r (N+1)))
  have put : ∀ l (i : Fin r), addSingle p (Tape.raw ident l) i.val = Tape.raw ident (l ++ f i) :=
    fun l i => Tape.push_raw ident l (.inr (.inl i))
  have h := gathering ident [] f b (fun i => decide (i ∈ S)) (addSingle p)
    (fun i => Bool.eq_iff_iff.mpr (by simp [mem])) put
  have g (l : List (Fin r)) : l.flatMap f = l.map (fun i => Sum.inr (Sum.inl i)) := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,ih];rfl
  rw [Tape.raw_nil,List.nil_append,g] at h
  exact h

end NR53.Ordinary.HI
