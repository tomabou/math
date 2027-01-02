import NR53.BindTravel

/-! The tagged run and the search have the same asymptotic bound per visit, and both stop changing data at the horizon. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

section
open Front
namespace JourneyData
variable (x : JourneyData F)

end JourneyData
end

/-! Initial directory from the actual tip array. Each real element supplies exactly one pointer. A dummy never needs a fabricated original label. -/
def baseTags (p : ℕ) (owner tip : Mem ℕ) :=
  bucket (fun i => owner (tip i)) (fun _ => true) p

def zeroBook (F : Type) [Field F] : Recovery.Book F := fun _ => junction F 0 (fun _ => zeroSel)

def initialLedger (F : Type) [Field F] (n p : ℕ) (owner tip : Mem ℕ) : Ledger F :=
  let tag := baseTags p owner tip
  (1,tab vacantSlot n (fun j =>
    let i := tag j - 1
    Slot.single (false,i,tip i)),zeroBook F)

theorem origin_at {n p : ℕ} {owner tip : Mem ℕ} {i : Fin p} {j : Fin n}
    (f : Function.Injective (fun k : Fin p => owner (tip k.val)))
    (e : owner (tip i.val) = j.val) :
    (initialLedger F n p owner tip).2.1 j.val = Slot.single (false,i.val,tip i.val) := by
  have v : baseTags p owner tip j.val = i.val + 1 := by
    rcases bucket_good (fun k => owner (tip k)) (fun _ => true) p j.val with
      ⟨_,h⟩|⟨k,l,_,u,r⟩
    · exact (h _ i.isLt rfl e).elim
    have g : (⟨k,l⟩ : Fin p) = i := f (u.trans e.symm)
    exact r.trans (congrArg (fun k : Fin p => k.val+1) g)
  simp only [initialLedger,tab_in _ _ j.isLt,v,Nat.add_sub_cancel]

abbrev StartArray := (ℕ × ℕ) × Mem ℕ × Mem ℕ

theorem origin_cost (a : I → StartArray) (b : Budget T)
    (n : ∀ i, ((a i).1.1:ℝ) ≤ T i) (p : ∀ i, ((a i).1.2:ℝ) ≤ T i) :
    Paid F a (fun i => initialLedger F (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2) T := by
  have w := Fixed.var (F:=F) (X:=StartArray)
  have y := Fixed.var (F:=F) (X:=StartArray × ℕ)
  have r := w.fst.snd.bucket (y.fst.snd.fst.get (y.fst.snd.snd.get y.snd)) (.bit true) a b p
  have u := Fixed.var (F:=F) (X:=StartArray × Mem ℕ)
  have v := Fixed.var (F:=F) (X:=(StartArray × Mem ℕ) × ℕ)
  have j := (v.fst.snd.get v.snd).dec (.num 1)
  have slot := Bind.fix_single ((Fixed.bit false).pair (j.pair (v.fst.fst.snd.snd.get j)))
  have t := (Paid.input.pair r).seq
    (u.fst.fst.fst.payTab (Bind.fix_single Bind.fix_ptr) slot _ b n)
  have z := Fixed.num (F:=F) (X:=StartArray) 0
  have e := (z.pair (z.pair z).empty).seq fixed_junction
  exact ((Fixed.num 1).paid a b).pair (t.pair (e.empty.paid a b))

end NR53.Packing
